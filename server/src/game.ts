// The game around the engine: who the players are, which fake post each market follows, when to feed
// readings, and the rules the engine does not know (submission limits, the judge, the market cap).
//
// This file never computes a price, a balance, a margin or a payout. Every such number comes from an engine
// reply and is passed on unchanged. The only arithmetic here is on time and on fake engagement counters.
import { appendFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { randomBytes } from "node:crypto";
import { Engine } from "./engine.ts";
import type { Reply } from "./engine.ts";
import { countersAt, fixtures } from "./fixtures.ts";
import type { Fixture } from "./fixtures.ts";
import { opens, refusalText } from "./judge.ts";

export const MAX_LIVE_MARKETS = 20;
export const MAX_SUBMISSIONS_PER_HOUR = 3;

type Event =
  | { t: "signup"; name: string; token: string }
  | { t: "submit"; player: number; fixture: string; now: number }
  | { t: "fund" | "defund"; player: number; market: number; amount: number; now: number }
  | { t: "cashout"; player: number; market: number; now: number }
  | { t: "trade"; player: number; market: number; size: number; now: number }
  | { t: "tick"; now: number }
  | { t: "remove"; market: number; now: number }
  | { t: "reset" };

type MarketMeta = {
  fixture: Fixture;
  spotter: number;
  openedAt: number;
  closesAt: number;
  vagueness: number;
  closed: boolean;
  removed: boolean;
  finalHeat: unknown;
  history: Array<{ now: number; heat: unknown }>;
};

export type Result = { ok: true; [key: string]: unknown } | { ok: false; error: string };

const refuse = (error: string): Result => ({ ok: false, error });

export class Game {
  private engine: Engine;
  private logPath: string;
  private players: Array<{ name: string; token: string }> = [];
  private byToken = new Map<string, number>();
  private markets: MarketMeta[] = [];
  private attempts = new Map<number, number[]>();
  season = 1;
  lastNow = 0;

  private constructor(engine: Engine, logPath: string) {
    this.engine = engine;
    this.logPath = logPath;
  }

  /** Start the engine and replay the saved events, so the game is where it was. */
  static async open(dataDir: string, binary: string): Promise<Game> {
    mkdirSync(dataDir, { recursive: true });
    const game = new Game(new Engine(binary), join(dataDir, "events.jsonl"));
    if (existsSync(game.logPath)) {
      for (const line of readFileSync(game.logPath, "utf8").split("\n")) {
        if (!line.trim()) continue;
        const result = await game.apply(JSON.parse(line) as Event, true);
        if (!result.ok) throw new Error(`replay failed at: ${line} (${result.error})`);
      }
    }
    return game;
  }

  stop(): void {
    this.engine.stop();
  }

  playerOf(token: string | undefined): number | undefined {
    return token === undefined ? undefined : this.byToken.get(token);
  }

  // ---- what players and the timer can do ----

  signup(name: string): Promise<Result> {
    const clean = name.trim().slice(0, 24);
    if (!/^[\p{L}\p{N}_ .-]{2,24}$/u.test(clean)) return Promise.resolve(refuse("Names are 2 to 24 letters, digits, spaces, dots, dashes or underscores."));
    if (this.players.some((p) => p.name.toLowerCase() === clean.toLowerCase())) return Promise.resolve(refuse("That name is taken."));
    return this.apply({ t: "signup", name: clean, token: randomBytes(24).toString("hex") });
  }

  submit(player: number, fixtureId: string, now: number): Promise<Result> {
    const fixture = fixtures.find((f) => f.id === fixtureId);
    if (!fixture) return Promise.resolve(refuse("No such post."));
    const recent = (this.attempts.get(player) ?? []).filter((t) => t > now - 3600);
    if (recent.length >= MAX_SUBMISSIONS_PER_HOUR) return Promise.resolve(refuse("You can submit 3 posts an hour. Try again later."));
    this.attempts.set(player, [...recent, now]);
    if (this.markets.some((m) => !m.closed && m.fixture.id === fixtureId)) return Promise.resolve(refuse("That post already has a market."));
    if (this.markets.filter((m) => !m.closed).length >= MAX_LIVE_MARKETS) return Promise.resolve(refuse("20 markets are live. Wait for one to close."));
    // Fake posts carry a fixed verdict; real posts will go through `judge()` (judge.ts) once there are any.
    if (!opens(fixture.verdict)) return Promise.resolve(refuse(refusalText(fixture.verdict)));
    return this.apply({ t: "submit", player, fixture: fixtureId, now });
  }

  fund(player: number, market: number, amount: number, now: number): Promise<Result> {
    return this.apply({ t: "fund", player, market, amount, now });
  }
  defund(player: number, market: number, amount: number, now: number): Promise<Result> {
    return this.apply({ t: "defund", player, market, amount, now });
  }
  /** With no open position, take everything at a market back to the wallet, profit included. */
  cashOut(player: number, market: number, now: number): Promise<Result> {
    return this.apply({ t: "cashout", player, market, now });
  }
  trade(player: number, market: number, size: number, now: number): Promise<Result> {
    return this.apply({ t: "trade", player, market, size, now });
  }
  /** Feed every live market a reading, liquidate, and close what has ended. */
  tick(now: number): Promise<Result> {
    return this.apply({ t: "tick", now });
  }
  /** An admin takes a market down. Everyone is paid what their seat is worth at that moment. */
  remove(market: number, now: number): Promise<Result> {
    return this.apply({ t: "remove", market, now });
  }
  reset(): Promise<Result> {
    return this.apply({ t: "reset" });
  }

  /** Everything the web app shows. Engine numbers are passed through untouched. */
  async view(now: number, player?: number): Promise<Record<string, unknown>> {
    const at = Math.max(now, this.lastNow);
    const state = await this.engine.send({ cmd: "state", now: at });
    const engineMarkets = state.markets as Array<Record<string, unknown>>;
    const markets = this.markets.map((meta, k) => ({
      ...(engineMarkets[k] ?? {}),
      label: meta.fixture.label,
      fixture: meta.fixture.id,
      data: meta.fixture.source,
      spotter: this.players[meta.spotter]?.name,
      vagueness: meta.vagueness,
      removed: meta.removed,
      final_heat: meta.finalHeat,
      history: meta.history,
      seats: ((engineMarkets[k]?.seats as Array<Record<string, unknown>>) ?? []).map((s) => ({ ...s, name: this.players[s.player as number]?.name })),
    }));
    const leaderboard = (state.leaderboard as Array<{ player: number; worth: unknown }>).map((row) => ({ ...row, name: this.players[row.player]?.name }));
    const wallets = state.wallets as unknown[];
    return {
      now: at,
      season: this.season,
      play_money: true,
      markets,
      leaderboard,
      me: player === undefined ? null : { player, name: this.players[player]?.name, wallet: wallets[player] },
      posts: fixtures.map((f) => ({ id: f.id, label: f.label, data: f.source, live: this.markets.some((m) => !m.closed && m.fixture.id === f.id) })),
    };
  }

  // ---- one path for every change, live or replayed ----

  private async apply(event: Event, replaying = false): Promise<Result> {
    const result = await this.run(event);
    if (result.ok && !replaying) appendFileSync(this.logPath, JSON.stringify(event) + "\n");
    return result;
  }

  private at(now: number): number {
    this.lastNow = Math.max(this.lastNow, now);
    return this.lastNow;
  }

  private static pass(reply: Reply): Result {
    return reply.ok ? { ...reply, ok: true } : refuse(reply.error === "refused" ? "The engine refused that." : String(reply.error));
  }

  private async run(event: Event): Promise<Result> {
    switch (event.t) {
      case "signup": {
        const reply = await this.engine.send({ cmd: "add_player" });
        if (!reply.ok) return Game.pass(reply);
        this.players.push({ name: event.name, token: event.token });
        this.byToken.set(event.token, reply.player as number);
        return { ok: true, player: reply.player, name: event.name, token: event.token };
      }
      case "submit": {
        const fixture = fixtures.find((f) => f.id === event.fixture);
        if (!fixture) return refuse("No such post.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "open_market", now, spotter: event.player, ...countersAt(fixture, 0) });
        if (!reply.ok) return Game.pass(reply);
        const state = await this.engine.send({ cmd: "state", now });
        const opened = (state.markets as Array<Record<string, unknown>>)[reply.market as number];
        this.markets.push({
          fixture,
          spotter: event.player,
          openedAt: opened.opened_at as number,
          closesAt: opened.closes_at as number,
          vagueness: fixture.verdict.vagueness,
          closed: false,
          removed: false,
          finalHeat: null,
          history: [{ now, heat: reply.heat }],
        });
        return { ok: true, market: reply.market, heat: reply.heat };
      }
      case "fund":
      case "defund":
        return Game.pass(await this.engine.send({ cmd: event.t, now: this.at(event.now), player: event.player, market: event.market, amount: event.amount }));
      case "cashout":
        return Game.pass(await this.engine.send({ cmd: "cash_out", now: this.at(event.now), player: event.player, market: event.market }));
      case "trade":
        return Game.pass(await this.engine.send({ cmd: "trade", now: this.at(event.now), player: event.player, market: event.market, size: event.size }));
      case "tick": {
        const now = this.at(event.now);
        const liquidated: Array<{ market: number; players: unknown }> = [];
        const closed: number[] = [];
        for (const [k, meta] of this.markets.entries()) {
          if (meta.closed) continue;
          if (now < meta.closesAt) {
            const reading = await this.engine.send({ cmd: "record", market: k, now, ...countersAt(meta.fixture, now - meta.openedAt) });
            if (reading.ok) meta.history.push({ now, heat: reading.heat });
            const sweep = await this.engine.send({ cmd: "liquidate", market: k, now });
            if (sweep.ok && (sweep.liquidated as unknown[]).length > 0) liquidated.push({ market: k, players: sweep.liquidated });
          } else {
            const end = await this.engine.send({ cmd: "close_market", market: k, now });
            if (end.ok) {
              meta.closed = true;
              meta.finalHeat = end.final_heat;
              meta.history.push({ now: meta.closesAt, heat: end.final_heat });
              closed.push(k);
            }
          }
        }
        return { ok: true, now, liquidated, closed };
      }
      case "remove": {
        const meta = this.markets[event.market];
        if (!meta || meta.closed) return refuse("That market is not live.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "void_market", market: event.market, now });
        if (!reply.ok) return Game.pass(reply);
        meta.closed = true;
        meta.removed = true;
        meta.finalHeat = reply.settled_at;
        meta.history.push({ now, heat: reply.settled_at });
        return { ok: true, market: event.market, settled_at: reply.settled_at };
      }
      case "reset": {
        const reply = await this.engine.send({ cmd: "season_reset" });
        if (!reply.ok) return refuse("A season can only end when every market is closed.");
        this.markets = [];
        this.season += 1;
        return { ok: true, season: this.season };
      }
    }
  }
}
