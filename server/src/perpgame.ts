// The SOON index game around its engine (docs/soon-perp.md): who the players are, which post each market is
// about, what counts as real, who may list and rule, and the event log.
//
// This file never computes a price, a balance, a margin or a payout. Every such number comes from a reply of
// the soon-perp process (docs/perp-protocol.md) and is passed on unchanged. The arithmetic here is on time,
// and one count: the opening level of a new market, which is the share of past markets that turned out real.
import { appendFileSync, existsSync, mkdirSync, readFileSync, renameSync } from "node:fs";
import { join } from "node:path";
import { randomBytes } from "node:crypto";
import { fileURLToPath } from "node:url";
import { Engine } from "./engine.ts";
import type { Reply } from "./engine.ts";
import { judge } from "./judge.ts";
import type { Model } from "./judge.ts";

/** Bump whenever a change to the Lean rules or the events would make a saved game replay differently. A saved
 *  game with another number (every heat game, for one) is set aside, not replayed. */
export const RULES_VERSION = 100;

export const MAX_LIVE_MARKETS = 20;
export type Finished = { season: number; podium: Array<{ name: string | undefined; worth: unknown }>; players: number; rumors: number; real: number; burgers: number };
/** Names a player cannot take: they would read as the game or its moderator speaking. Checked without spaces and dots. */
const RESERVED = /^(s[o0👀]{1,2}n|tradesoon|moderator|mod|admin|house|thehouse|official|system|support)$/iu;
/** A name as the eye reads it, for telling look-alikes apart: compatibility forms folded (full-width letters),
 *  lower case, the Cyrillic and Greek letters that look like Latin ones swapped for them, and spaces, dots,
 *  dashes and underscores dropped. Two names with the same skeleton are the same name to a reader. */
const LOOKALIKE: Record<string, string> = { "а": "a", "е": "e", "о": "o", "р": "p", "с": "c", "х": "x", "у": "y", "і": "i", "ј": "j", "ѕ": "s", "к": "k", "м": "m", "т": "t", "в": "b", "н": "h", "α": "a", "ο": "o", "ρ": "p", "ε": "e", "ι": "i", "κ": "k", "ν": "v", "τ": "t", "υ": "u", "χ": "x", "0": "o", "1": "l" };
export function skeleton(name: string): string {
  return [...name.normalize("NFKC").toLowerCase()].map((ch) => LOOKALIKE[ch] ?? ch).join("").replace(/[\s_.\-]/g, "");
}
/** Rows of the players table sent to a page. */
export const BOARD_ROWS = 100;
/** How long one reading of the engine's state serves every reader, in milliseconds. */
const SNAPSHOT_MS = 1500;
/** The chart's points as sent to a page: at most `CHART_POINTS`, evenly picked, always with the first and last. */
const CHART_POINTS = 160;
function thin<T>(points: T[]): T[] {
  if (points.length <= CHART_POINTS) return points;
  const step = (points.length - 1) / (CHART_POINTS - 1);
  return Array.from({ length: CHART_POINTS }, (_, i) => points[Math.round(i * step)]);
}
interface Snapshot {
  at: number;
  state: Record<string, unknown>;
  engineMarkets: Array<Record<string, unknown>>;
  engineClaims: Array<{ expires_at: number } | null>;
  seatOf: Array<Map<number, Record<string, unknown>>>;
  holders: number[];
  board: Array<{ player: number; worth: unknown; name?: string }>;
  rankOf: Map<number, number>;
}
export const MAX_SUBMISSIONS_PER_HOUR = 3;
export const MAX_PENDING = 30;
/** A post nobody decided on is dropped from the queue after this long. */
export const PENDING_SECONDS = 24 * 3600;
/** Only fresh hints are listed. */
export const MAX_POST_AGE = 7 * 24 * 3600;
/** The moderator may list an older post: they can see for themselves that the rumor is still open. */
export const MODERATOR_POST_AGE = 30 * 24 * 3600;
export const SEASON_SECONDS = 7 * 24 * 3600;
/** The half-lives a moderator may pick: one day, three days, a week. */
export const HALF_LIVES = [86400, 259200, 604800];
/** Markets the moderator lists directly are opened by this house player: nobody can sign up under the name
 *  (sign-up names have no emoji), its token is never given out, and it is left off the leaderboard. */
export const HOUSE_NAME = "S\u{1F440}N";
const POINT = 1_000_000;

/** Where `lake build soon-perp` puts the binary. */
export function perpBinary(): string {
  const name = process.platform === "win32" ? "soon-perp.exe" : "soon-perp";
  return fileURLToPath(new URL(`../../.lake/build/bin/${name}`, import.meta.url));
}

/** A link to a post on X: the handle and the post's id. Nothing else is accepted. */
const X_LINK = /^https:\/\/(?:www\.|mobile\.)?(?:x|twitter)\.com\/([A-Za-z0-9_]{1,15})\/status\/(\d{5,25})(?:[/?#].*)?$/;
/** X builds a post's id from the time it was posted. Seconds since 1970. */
export const postTime = (id: string): number => Math.floor((Number(BigInt(id) >> 22n) + 1288834974657) / 1000);
const clean = (s: string | undefined, max: number): string => (s ?? "").replace(/[\u0000-\u0008\u000b-\u001f]/g, " ").trim().slice(0, max);

type Advice = { qualifies: boolean; vagueness: number; reason: string };
type Listing = { handle: string; postId: string; text?: string; realIf: string; half: number; opening: number; vagueness: number | null };
type Pending = { id: number; player: number; at: number; handle: string; postId: string; text?: string; advice?: Advice;
  /** What the sender thinks should count as real: a suggestion for the moderator, who sets the terms. */
  suggest?: string };

type Event =
  | { t: "signup"; name: string; token: string }
  | { t: "rekey"; player: number; token: string }
  | { t: "rename"; player: number; name: string }
  // Left over from the removed "show who you are" feature. Old saved games may hold them; they do nothing.
  | { t: "claim"; now: number }
  | { t: "proof"; now: number }
  | { t: "verify"; now: number }
  | { t: "pending"; now: number; post: Pending }
  | { t: "reject"; id: number; now: number }
  | { t: "list"; now: number; player: number; post: Listing; pending?: number }
  | { t: "fund" | "defund"; player: number; market: number; amount: number; now: number }
  | { t: "trade"; player: number; market: number; size: number; now: number }
  | { t: "cashout"; player: number; market: number; now: number }
  | { t: "tick"; now: number }
  | { t: "rule"; market: number; now: number; evidence: string }
  | { t: "call"; player: number; market: number; now: number; evidence: string }
  | { t: "dispute"; player: number; market: number; now: number; counter?: string }
  | { t: "notreal"; market: number; now: number }
  | { t: "remove"; market: number; now: number; season?: boolean }
  | { t: "block"; author: string }
  | { t: "reset"; now: number };

type MarketMeta = Listing & {
  /** The account in capitals; a second market on the same account in a season is NAME-2, and so on. */
  ticker: string;
  spotter: number;
  openedAt: number;
  /** live, or how it ended: real, faded (starved), removed (by an admin). */
  outcome: "live" | "real" | "faded" | "removed";
  settledAt: unknown;
  evidence?: string;
  /** An open call that the post is real: who made it, their evidence, who disputes it and their link. The
   *  bonds and the deadline are the engine's. */
  call?: { claimant: number; evidence: string; disputer?: number; counter?: string };
  history: Array<{ now: number; price: unknown }>;
};

export type Result = { ok: true; [key: string]: unknown } | { ok: false; error: string };
const refuse = (error: string): Result => ({ ok: false, error });

export type Options = { judgeModel?: Model; onSaved?: (urgent: boolean) => void; wallClock?: () => number; halfLives?: number[] };

export class PerpGame {
  private engine: Engine;
  private logPath: string;
  private judgeModel?: Model;
  private onSaved?: (urgent: boolean) => void;
  private wallClock: () => number;
  private halfLives: number[];
  private players: Array<{ name: string; token: string }> = [];
  private byToken = new Map<string, number>();
  private markets: MarketMeta[] = [];
  private pending: Pending[] = [];
  private pendingSeen = 0;
  private blocked = new Set<string>();
  private attempts = new Map<number, number[]>();
  private notices = new Map<number, Array<{ now: number; text: string }>>();
  /** How past markets ended, over every season: the opening level of the next one comes from this. */
  private record = { real: 0, faded: 0 };
  /** Posts that turned out real, in any season: they are never listed again. */
  private cameTrue = new Set<string>();
  season = 1;
  lastNow = 0;
  /** When this game began, in seconds since 1970. */
  epoch = 0;
  private seasonStart = 0;
  /** The last things players did, for the page's "Just happened" list: who, which market, what. */
  private feed: Array<{ now: number; player: number; ticker: string; what: "bought" | "sold" | "liquidated" | "called"; paid?: unknown }> = [];
  private did(now: number, player: number, ticker: string, what: "bought" | "sold" | "liquidated" | "called", paid?: unknown): void {
    if (player === this.house()) return;
    this.feed.push({ now, player, ticker, what, paid });
    if (this.feed.length > 40) this.feed.shift();
  }
  private lastSeason: Finished | null = null;
  /** Every finished season, for its results card. */
  private finished = new Map<number, Finished>();

  private constructor(engine: Engine, logPath: string, options: Options) {
    this.engine = engine;
    this.logPath = logPath;
    this.judgeModel = options.judgeModel;
    this.onSaved = options.onSaved;
    this.wallClock = options.wallClock ?? (() => Math.floor(Date.now() / 1000));
    this.halfLives = options.halfLives ?? HALF_LIVES;
  }

  /** Start the engine and replay the saved events, so the game is where it was. */
  static async open(dataDir: string, binary: string, options: Options = {}): Promise<PerpGame> {
    mkdirSync(dataDir, { recursive: true });
    const game = new PerpGame(new Engine(binary), join(dataDir, "events.jsonl"), options);
    if (existsSync(game.logPath)) {
      const lines = readFileSync(game.logPath, "utf8").split("\n").filter((l) => l.trim());
      let head: { t?: string; v?: number; epoch?: number } = {};
      try {
        head = JSON.parse(lines[0] ?? "") as typeof head;
      } catch {
        head = {};
      }
      if (head.t !== "rules" || head.v !== RULES_VERSION) {
        // A game is restored by replaying its events through the rules. A game saved under other rules (the
        // heat game, for one) cannot be replayed here. Keep it aside and start a new game.
        const aside = join(dataDir, `events.before-rules-${RULES_VERSION}.${Date.now()}.jsonl`);
        renameSync(game.logPath, aside);
        console.warn(`The saved game was played under other rules. It is kept at ${aside}; a new game starts.`);
      } else {
        game.epoch = Number.isSafeInteger(head.epoch) ? (head.epoch as number) : 0;
        for (const line of lines.slice(1)) {
          const result = await game.apply(JSON.parse(line) as Event, true);
          if (!result.ok) throw new Error(`replay failed at: ${line} (${result.error})`);
        }
      }
    }
    if (!existsSync(game.logPath)) {
      game.epoch = Math.floor(Date.now() / 1000);
      appendFileSync(game.logPath, JSON.stringify({ t: "rules", v: RULES_VERSION, epoch: game.epoch }) + "\n");
      game.onSaved?.(true);
    }
    return game;
  }

  stop(): void {
    this.engine.stop();
  }

  /** The moderator gives a player a new sign-in: the old one stops working. For a player who lost theirs. */
  rekey(name: string): Promise<Result> {
    const want = name.trim().toLowerCase();
    const player = this.players.findIndex((p) => p.name.toLowerCase() === want);
    if (player < 0 || player === this.house()) return Promise.resolve(refuse("No player has that name."));
    return this.apply({ t: "rekey", player, token: randomBytes(24).toString("hex") });
  }

  /** The moderator gives a player another name: for a name that should not be on a public table. Blank makes
   *  it "player N". Their money, positions and sign-in stay as they are. */
  rename(name: string, to: string): Promise<Result> {
    const player = this.players.findIndex((p) => p.name.toLowerCase() === name.trim().toLowerCase());
    if (player < 0 || player === this.house()) return Promise.resolve(refuse("No player has that name."));
    const tidy = to.trim().slice(0, 24) || `player ${player}`;
    if (!/^[\p{L}\p{N}_ .-]{2,24}$/u.test(tidy)) return Promise.resolve(refuse("Names are 2 to 24 letters, digits, spaces, dots, dashes or underscores."));
    if (this.players.some((p, i) => i !== player && skeleton(p.name) === skeleton(tidy))) return Promise.resolve(refuse("That name is taken."));
    return this.apply({ t: "rename", player, name: tidy });
  }

  playerOf(token: string | undefined): number | undefined {
    return token === undefined ? undefined : this.byToken.get(token);
  }

  private house(): number {
    return this.players.findIndex((p) => p.name === HOUSE_NAME);
  }

  // ---- what players and the moderator can do ----

  signup(name: string): Promise<Result> {
    const tidy = name.trim().slice(0, 24);
    if (!/^[\p{L}\p{N}_ .-]{2,24}$/u.test(tidy)) return Promise.resolve(refuse("Names are 2 to 24 letters, digits, spaces, dots, dashes or underscores."));
    if (this.players.some((p) => skeleton(p.name) === skeleton(tidy))) return Promise.resolve(refuse("That name is taken."));
    if (RESERVED.test(skeleton(tidy)) || RESERVED.test(tidy.replace(/[\s_.-]/g, ""))) return Promise.resolve(refuse("That name is kept for the game itself. Pick another."));
    return this.apply({ t: "signup", name: tidy, token: randomBytes(24).toString("hex") });
  }

  /** The level the next market opens at, in millionths of a point: the share of past markets that turned out
   *  real, starting from 15 before there is a record, and kept between 3 and 40. */
  openingLevel(): number {
    const done = this.record.real + this.record.faded;
    const percent = Math.round((100 * (this.record.real + 1.5)) / (done + 10));
    return Math.min(40, Math.max(3, percent)) * POINT;
  }

  /** The checks every listing passes, whoever lists it. */
  private checkLink(link: string, now: number, maxAge = MAX_POST_AGE): { handle: string; postId: string } | { error: string } {
    if (now >= this.seasonStart + SEASON_SECONDS) return { error: "This season is over. The next one starts when the last markets close." };
    const match = X_LINK.exec(link.trim());
    if (!match) return { error: "Paste a link to a post on X, like https://x.com/name/status/123..." };
    const [, handle, postId] = match;
    if (this.blocked.has(handle.toLowerCase())) return { error: "Posts from that account cannot be listed." };
    const age = this.wallClock() - postTime(postId);
    if (age < -300) return { error: "That link does not point to a real post." };
    if (age > maxAge) return { error: `That post is more than ${maxAge === MAX_POST_AGE ? "a week" : "30 days"} old (posted ${Math.floor(age / 86400)} days ago).` };
    if (this.cameTrue.has(postId)) return { error: "That post already turned out real." };
    if (this.markets.some((m) => m.outcome === "live" && m.postId === postId)) return { error: "That post already has a market." };
    if (this.markets.filter((m) => m.outcome === "live").length >= MAX_LIVE_MARKETS) return { error: "20 markets are live. Wait for one to end." };
    return { handle, postId };
  }

  private waiting(now: number): Pending[] {
    return this.pending.filter((p) => p.at + PENDING_SECONDS > now);
  }

  /** Whether a post has had a market this season, whatever became of it. */
  hasPost(link: string): boolean {
    const match = X_LINK.exec(link.trim());
    return match !== null && this.markets.some((m) => m.postId === match[2]);
  }

  /** A player sends a post to the moderator. Nothing opens until the moderator approves it. */
  async submit(player: number, post: { link: string; text?: string; bigAccount: boolean; suggest?: string }, now: number): Promise<Result> {
    const recent = (this.attempts.get(player) ?? []).filter((t) => t > now - 3600);
    if (recent.length >= MAX_SUBMISSIONS_PER_HOUR) return refuse("You can send 3 posts an hour. Try again later.");
    this.attempts.set(player, [...recent, now]);
    const link = this.checkLink(post.link, now);
    if ("error" in link) return refuse(link.error);
    if (!post.bigAccount) return refuse("Only posts from big public accounts (100,000 followers or more). Tick the box if this is one.");
    const waiting = this.waiting(now);
    if (waiting.some((p) => p.postId === link.postId)) return refuse("That post is already waiting for the moderator.");
    if (waiting.length >= MAX_PENDING) return refuse("The moderator's queue is full. Try again later.");
    const text = clean(post.text, 600) || undefined;
    let advice: Advice | undefined;
    if (this.judgeModel && text) {
      const verdict = await judge(text, this.judgeModel);
      // Off-limits topics are refused outright. Otherwise the judge only advises the moderator.
      if (verdict.off_limits.length > 0) return refuse(`Off limits: ${verdict.off_limits.join(", ")}.`);
      advice = { qualifies: verdict.qualifies && verdict.vagueness >= 60, vagueness: verdict.vagueness, reason: verdict.reason };
    }
    const sent = await this.apply({ t: "pending", now, post: { id: this.pendingSeen, player, at: now, handle: link.handle, postId: link.postId, text, advice, suggest: clean(post.suggest, 200) || undefined } });
    return sent.ok ? { ok: true, pending: true } : sent;
  }

  /** The terms a moderator sets when listing: what counts as real, how fast the index bleeds, and optionally
   *  the opening level in whole points (otherwise it comes from the record). */
  private terms(t: { realIf: string; half: number; opening?: number }): { realIf: string; half: number; opening: number } | { error: string } {
    const realIf = clean(t.realIf, 200);
    if (realIf.length < 10) return { error: "Say in one line what will count as real (at least 10 characters)." };
    if (!this.halfLives.includes(t.half)) return { error: "Pick a half-life: one day, three days or a week." };
    if (t.opening !== undefined && !(Number.isSafeInteger(t.opening) && t.opening >= 1 && t.opening <= 60)) return { error: "The opening level is a whole number from 1 to 60." };
    return { realIf, half: t.half, opening: t.opening === undefined ? this.openingLevel() : t.opening * POINT };
  }

  /** The moderator's queue. */
  /** A finished season, for its results card and link preview. */
  seasonResults(season: number): Finished | undefined {
    return this.finished.get(season);
  }

  /** The last things players did, newest first. Kept, but no longer sent to the page: with few players it mostly
   *  showed who was a test account. */
  recent(now: number): Array<{ ago: number; name?: string; ticker: string; what: string; paid?: unknown }> {
    return this.feed.slice(-12).reverse().map((f) => ({ ago: Math.max(0, now - f.now), name: this.players[f.player]?.name, ticker: f.ticker, what: f.what, paid: f.paid }));
  }

  /** The words of a market for its share card and link preview: the live market with that ticker, else the latest. */
  share(ticker: string): { ticker: string; handle: string; text?: string; realIf: string; live: boolean } | undefined {
    const same = this.markets.filter((m) => m.ticker === ticker);
    const m = same.find((x) => x.outcome === "live") ?? same[same.length - 1];
    return m && { ticker: m.ticker, handle: m.handle, text: m.text, realIf: m.realIf, live: m.outcome === "live" };
  }

  queue(now: number): Record<string, unknown> {
    return {
      ok: true,
      opening_next: this.openingLevel(),
      calls: this.markets.flatMap((m, k) => (m.outcome === "live" && m.call ? [{ market: k, ticker: m.ticker, real_if: m.realIf, by: this.players[m.call.claimant]?.name, evidence: m.call.evidence, disputed_by: m.call.disputer === undefined ? null : this.players[m.call.disputer]?.name, counter: m.call.counter ?? null }] : [])),
      queue: this.waiting(now).map((p) => ({ id: p.id, suggest: p.suggest ?? null, by: this.players[p.player]?.name, link: `https://x.com/${p.handle}/status/${p.postId}`, handle: p.handle, sent_minutes_ago: Math.floor((now - p.at) / 60), posted_minutes_ago: Math.max(0, Math.floor((this.wallClock() - postTime(p.postId)) / 60)), text: p.text ?? null, advice: p.advice ?? null })),
    };
  }

  /** The moderator approves a waiting post and sets its terms. The player who sent it is the spotter. */
  /** List a waiting post. `words` are the post's own words, typed by the moderator for the share card when the
   *  player gave none (or to correct them). */
  async approve(id: number, terms: { realIf: string; half: number; opening?: number }, now: number, words?: string): Promise<Result> {
    const p = this.waiting(now).find((q) => q.id === id);
    if (!p) return refuse("That post is not waiting any more.");
    const link = this.checkLink(`https://x.com/${p.handle}/status/${p.postId}`, now);
    if ("error" in link) return refuse(link.error);
    const t = this.terms(terms);
    if ("error" in t) return refuse(t.error);
    return this.apply({ t: "list", now, player: p.player, pending: id, post: { handle: p.handle, postId: p.postId, text: clean(words, 600) || p.text, ...t, vagueness: p.advice?.vagueness ?? null } });
  }

  reject(id: number, now: number): Promise<Result> {
    if (!this.waiting(now).some((q) => q.id === id)) return Promise.resolve(refuse("That post is not waiting any more."));
    return this.apply({ t: "reject", id, now });
  }

  /** The moderator lists a post directly. The house player is the spotter, so nobody playing gets the bonus. */
  async addByModerator(post: { link: string; text?: string; realIf: string; half: number; opening?: number }, now: number): Promise<Result> {
    const link = this.checkLink(post.link, now, MODERATOR_POST_AGE);
    if ("error" in link) return refuse(link.error);
    if (this.waiting(now).some((p) => p.postId === link.postId)) return refuse("A player already sent that post. Approve it in the queue instead.");
    const t = this.terms(post);
    if ("error" in t) return refuse(t.error);
    if (this.house() < 0) {
      const made = await this.apply({ t: "signup", name: HOUSE_NAME, token: randomBytes(24).toString("hex") });
      if (!made.ok) return made;
    }
    return this.apply({ t: "list", now, player: this.house(), post: { handle: link.handle, postId: link.postId, text: clean(post.text, 600) || undefined, ...t, vagueness: null } });
  }

  /** The moderator rules a post real, with a link to the evidence. Everything settles at 100. */
  async rule(market: number, evidence: string, now: number): Promise<Result> {
    const url = evidence.trim();
    if (!/^https:\/\/[^\s<>"']{4,300}$/.test(url)) return refuse("Give a link (https://...) to what makes it real.");
    // The timer runs first, so the ruling finds the market as the rules leave it at this moment: a long already
    // under its margin is liquidated before the ruling, not paid at 100 because the ruling came before the timer.
    if (this.markets[market]?.outcome === "live") await this.tick(now);
    return this.apply({ t: "rule", market, now, evidence: url });
  }
  /** A player calls a post real, with a link as evidence, and posts the bond. If nobody disputes it within the
   *  window, the market settles at 100. */
  call(player: number, market: number, evidence: string, now: number): Promise<Result> {
    const url = evidence.trim();
    if (!/^https:\/\/[^\s<>"']{4,300}$/.test(url)) return Promise.resolve(refuse("Give a link (https://...) to what makes it real."));
    return this.apply({ t: "call", player, market, now, evidence: url });
  }
  /** Another player disputes an open call and posts the same bond. The moderator then decides. */
  dispute(player: number, market: number, counter: string | undefined, now: number): Promise<Result> {
    const url = (counter ?? "").trim();
    if (url && !/^https:\/\/[^\s<>"']{4,300}$/.test(url)) return Promise.resolve(refuse("The link has to start with https://, or leave it empty."));
    return this.apply({ t: "dispute", player, market, now, ...(url ? { counter: url } : {}) });
  }
  /** The moderator finds an open call wrong. The market carries on. */
  notReal(market: number, now: number): Promise<Result> {
    return this.apply({ t: "notreal", market, now });
  }

  /** An admin takes a market down. Everyone is paid what their seat is worth at the mark. */
  remove(market: number, now: number): Promise<Result> {
    return this.apply({ t: "remove", market, now });
  }
  /** An admin stops an account's posts from being listed. Its live markets are not touched. */
  block(author: string): Promise<Result> {
    const handle = author.trim().replace(/^@/, "").toLowerCase();
    return /^[a-z0-9_]{1,15}$/.test(handle) ? this.apply({ t: "block", author: handle }) : Promise.resolve(refuse("Which account?"));
  }
  /** End the season now (an admin, or the weekly timer). Only when every market has ended. */
  reset(now: number = this.lastNow): Promise<Result> {
    return this.apply({ t: "reset", now });
  }

  fund(player: number, market: number, amount: number, now: number): Promise<Result> {
    return this.apply({ t: "fund", player, market, amount, now });
  }
  defund(player: number, market: number, amount: number, now: number): Promise<Result> {
    return this.apply({ t: "defund", player, market, amount, now });
  }
  trade(player: number, market: number, size: number, now: number): Promise<Result> {
    return this.apply({ t: "trade", player, market, size, now });
  }
  cashOut(player: number, market: number, now: number): Promise<Result> {
    return this.apply({ t: "cashout", player, market, now });
  }

  /** What a trade would cost right now. Changes nothing and is not logged. */
  async quote(market: number, size: number, now: number, player?: number, amount = 0): Promise<Result> {
    if (this.markets[market]?.outcome !== "live") return refuse("That market is not live.");
    return PerpGame.pass(await this.engine.send({ cmd: "quote", market, size, now: Math.max(now, this.lastNow), ...(player === undefined ? {} : { player, amount }) }));
  }

  /**
   * For testing: a named player places `count` random bets, as if they had tapped the buttons themselves. A
   * random live market, a random side, a random amount from what is in their wallet. The sizes come from the
   * engine's own quotes, the way the page finds them, and every bet is an ordinary deposit and trade in the log.
   */
  async randomBets(name: string, count: number, now: number, random: () => number = Math.random): Promise<Result> {
    const player = this.players.findIndex((p) => p.name.toLowerCase() === name.trim().toLowerCase());
    if (player < 0 || player === this.house()) return refuse("No player has that name.");
    const placed: string[] = [];
    for (let i = 0; i < Math.min(Math.max(1, Math.floor(count) || 1), 10); i++) {
      const view = (await this.view(now, player)) as { markets: Array<{ k: number; open: boolean; ticker: string; price: unknown }>; me: { wallet: unknown } };
      const live = view.markets.filter((m) => m.open), wallet = Number(view.me.wallet);
      if (!live.length) return placed.length ? { ok: true, placed } : refuse("There is no live market to bet on.");
      if (wallet < 50 * POINT) break;
      const m = live[Math.floor(random() * live.length)], side = random() < 0.5 ? 1 : -1;
      const amount = Math.round(Math.min(wallet * 0.4, (100 + random() * 1400) * POINT));
      const price = Math.max(Number(m.price), 10_000);
      let size = Math.max(1, Math.floor(side > 0 ? (amount / price) * POINT : (amount / (100 * POINT - price)) * POINT * 1.2)), fits = false;
      for (let tries = 0; tries < 16 && size >= 1; tries++, size = Math.floor(size * 0.9)) {
        const q = (await this.quote(m.k, side * size, now, player, amount)) as { ok: boolean; accepted?: boolean };
        if (q.ok && q.accepted) { fits = true; break; }
      }
      if (!fits) continue;
      if (!(await this.fund(player, m.k, amount, now)).ok) continue;
      const traded = await this.trade(player, m.k, side * size, now);
      if (traded.ok) placed.push(`${side > 0 ? "long" : "short"} ${m.ticker}-USDC with ${Math.round(amount / POINT).toLocaleString("en-US")}`);
      else await this.cashOut(player, m.k, now); // refused after all: the deposit goes back
    }
    return placed.length ? { ok: true, placed } : refuse("No bet went through: the wallet may be empty.");
  }

  /** The words shown for a listed post's terms, by its link. Not logged: the starter list sets them at every start. */
  retext(link: string, realIf: string): void {
    const match = X_LINK.exec(link.trim());
    const meta = match && this.markets.find((m) => m.postId === match[2]);
    if (meta) meta.realIf = realIf.trim().slice(0, 200);
  }

  /** The timer: marks follow prices, longs under maintenance margin are liquidated, faded markets settle. */
  async tick(now: number): Promise<Result> {
    let result = await this.apply({ t: "tick", now });
    // The engine's tick looks at a market's price before it liquidates there. A liquidation is a sale, and a sale
    // can take the price to 0.5 or under: such a market would stay live, refusing every trade, until the next
    // tick. So after a tick that liquidated someone, look once more at the same moment (at most three times;
    // each look is an ordinary tick in the saved game).
    type Row = { market: number; liquidated: number[]; faded: boolean; upheld: boolean; mark: unknown };
    for (let look = 0; look < 3 && result.ok; look++) {
      const rows = result.markets as Row[];
      if (!rows.some((r) => r.liquidated.length > 0 && !r.faded && !r.upheld)) break;
      const again = await this.apply({ t: "tick", now });
      if (!again.ok) break;
      const later = new Map((again.markets as Row[]).map((r) => [r.market, r]));
      result = { ...result, quiet: false, markets: rows.map((r) => { const l = later.get(r.market); return l ? { ...r, liquidated: [...r.liquidated, ...l.liquidated], faded: l.faded, upheld: l.upheld, mark: l.mark } : r; }) };
    }
    // A season ends on time: a week after it began, every market still live is closed at its mark (the engine's
    // void: positions are paid at the mark, bonds of an open call go back), and then the season resets.
    if (result.ok && now >= this.seasonStart + SEASON_SECONDS && this.players.length > 0) {
      for (let k = 0; k < this.markets.length; k++) {
        if (this.markets[k].outcome === "live") await this.apply({ t: "remove", market: k, now, season: true });
      }
      if (!this.markets.every((m) => m.outcome !== "live")) return result;
      const ended = await this.apply({ t: "reset", now });
      if (ended.ok) return { ...result, season_ended: this.season - 1 };
    }
    return result;
  }

  /** Everything the web app shows. Engine numbers are passed through untouched. */
  async view(now: number, player?: number): Promise<Record<string, unknown>> {
    const { at, state, engineMarkets, engineClaims, seatOf, holders, board, rankOf } = await this.snapshot(now);
    const markets = this.markets.map((meta, k) => {
      const e = engineMarkets[k] ?? {};
      return {
        k,
        ticker: meta.ticker,
        author: meta.handle,
        link: `https://x.com/${meta.handle}/status/${meta.postId}`,
        text: meta.text ?? null,
        real_if: meta.realIf,
        vagueness: meta.vagueness,
        spotter: this.players[meta.spotter]?.name,
        opened_at: meta.openedAt,
        outcome: meta.outcome,
        open: meta.outcome === "live",
        settled_at: meta.settledAt,
        evidence: meta.evidence ?? null,
        call: meta.outcome === "live" && meta.call ? { by: this.players[meta.call.claimant]?.name, mine: meta.call.claimant === player, evidence: meta.call.evidence, disputed_by: meta.call.disputer === undefined ? null : this.players[meta.call.disputer]?.name, counter: meta.call.counter ?? null, expires_at: engineClaims[k]?.expires_at ?? null } : null,
        price: meta.outcome === "live" ? e.price : meta.settledAt,
        mark: e.mark,
        opening: e.opening,
        half: e.half,
        bleed: e.bleed,
        net: e.net,
        history: thin(meta.history),
        seat: player === undefined ? null : (seatOf[k]?.get(player) ?? null),
        players: holders[k] ?? 0,
      };
    });
    const wallets = state.wallets as unknown[];
    // The page gets the top of the table, and the reader's own row if it is further down.
    const mine = player === undefined ? undefined : rankOf.get(player);
    const leaderboard = mine !== undefined && mine >= BOARD_ROWS ? [...board.slice(0, BOARD_ROWS), { ...board[mine], rank: mine + 1 }] : board.slice(0, BOARD_ROWS);
    return {
      now: at,
      season: this.season,
      season_ends_at: this.seasonStart + SEASON_SECONDS,
      last_season: this.lastSeason,
      play_money: true,
      opening_next: this.openingLevel(),
      bond: state.bond,
      finder: state.finder,
      record: this.record,
      // Which build is answering (the commit Render deployed), so a deploy can be confirmed from outside.
      build: (process.env.RENDER_GIT_COMMIT ?? "").slice(0, 7) || undefined,
      markets,
      leaderboard,
      players: board.length,
      me: player === undefined ? null : { player, name: this.players[player]?.name, wallet: wallets[player], notices: (this.notices.get(player) ?? []).slice().reverse(), waiting: this.waiting(at).filter((p) => p.player === player).map((p) => ({ handle: p.handle, link: `https://x.com/${p.handle}/status/${p.postId}` })) },
    };
  }

  /**
   * What every reader's page is built from: one question to the engine, shared by everyone who asks within
   * `SNAPSHOT_MS`, and thrown away by any change. With a crowd the page data is asked for far more often than
   * anything changes, and the engine's full state grows with the number of players.
   */
  private snap?: { made: number; value: Promise<Snapshot> };
  private snapshot(now: number): Promise<Snapshot> {
    if (this.snap && Date.now() - this.snap.made < SNAPSHOT_MS) return this.snap.value;
    const at = Math.max(now, this.lastNow);
    const value = this.engine.send({ cmd: "state", now: at }).then((state) => {
      const engineMarkets = state.markets as Array<Record<string, unknown>>;
      const seatOf: Array<Map<number, Record<string, unknown>>> = [], holders: number[] = [];
      for (const e of engineMarkets) {
        const seats = (e.seats as Array<Record<string, unknown>> | undefined) ?? [];
        seatOf.push(new Map(seats.map((s) => [s.player as number, s])));
        holders.push(seats.filter((s) => s.pos !== 0).length);
      }
      const board = (state.leaderboard as Array<{ player: number; worth: unknown }>).filter((row) => row.player !== this.house()).map((row) => ({ ...row, name: this.players[row.player]?.name }));
      return { at, state, engineMarkets, engineClaims: (state.claims as Array<{ expires_at: number } | null> | undefined) ?? [], seatOf, holders, board, rankOf: new Map(board.map((row, i) => [row.player, i])) };
    });
    const entry = { made: Date.now(), value };
    this.snap = entry;
    value.catch(() => { if (this.snap === entry) this.snap = undefined; });
    return value;
  }

  // ---- one path for every change, live or replayed ----

  private tell(player: number, now: number, text: string): void {
    const list = this.notices.get(player) ?? [];
    list.push({ now, text });
    this.notices.set(player, list.slice(-20));
  }

  private at(now: number): number {
    this.lastNow = Math.max(this.lastNow, now);
    return this.lastNow;
  }

  private static pass(reply: Reply): Result {
    return reply.ok ? { ...reply, ok: true } : refuse(reply.error === "refused" ? "The engine refused that." : String(reply.error));
  }

  private async apply(event: Event, replaying = false): Promise<Result> {
    const result = await this.run(event);
    this.snap = undefined;
    if (result.ok && !replaying) {
      appendFileSync(this.logPath, JSON.stringify(event) + "\n");
      // A tick that changed nothing anyone can see may be saved lazily; everything else is saved at once.
      this.onSaved?.(event.t !== "tick" || result.quiet !== true);
    }
    return result;
  }

  /** Everyone holding a position or money at a market, from the engine's own state. */
  private async seated(market: number, now: number): Promise<number[]> {
    const state = await this.engine.send({ cmd: "state", now });
    const seats = ((state.markets as Array<Record<string, unknown>>)[market]?.seats as Array<{ player: number }>) ?? [];
    return seats.map((s) => s.player);
  }

  private note(meta: MarketMeta, now: number, price: unknown): void {
    meta.history.push({ now, price });
    if (meta.history.length > 600) meta.history.splice(1, meta.history.length - 600);
  }

  private async run(event: Event): Promise<Result> {
    switch (event.t) {
      case "signup": {
        const reply = await this.engine.send({ cmd: "add_player" });
        if (!reply.ok) return PerpGame.pass(reply);
        this.players.push({ name: event.name, token: event.token });
        this.byToken.set(event.token, reply.player as number);
        return { ok: true, player: reply.player, name: event.name, token: event.token };
      }
      case "rename": {
        const p = this.players[event.player];
        if (!p) return refuse("No such player.");
        p.name = event.name;
        this.tell(event.player, this.lastNow, `The moderator changed your name to ${event.name}.`);
        return { ok: true, name: event.name };
      }
      case "rekey": {
        const p = this.players[event.player];
        if (!p) return refuse("No such player.");
        this.byToken.delete(p.token);
        p.token = event.token;
        this.byToken.set(event.token, event.player);
        return { ok: true, name: p.name, token: event.token };
      }
      case "claim":
      case "proof":
      case "verify":
        this.at(event.now);
        return { ok: true };
      case "pending": {
        const now = this.at(event.now);
        this.pending = this.pending.filter((p) => p.at + PENDING_SECONDS > now);
        this.pending.push(event.post);
        this.pendingSeen = Math.max(this.pendingSeen, event.post.id + 1);
        return { ok: true };
      }
      case "reject": {
        const now = this.at(event.now);
        const p = this.pending.find((q) => q.id === event.id);
        if (!p) return refuse("That post is not waiting any more.");
        this.pending = this.pending.filter((q) => q.id !== event.id);
        this.tell(p.player, now, `The moderator did not list your post by @${p.handle}.`);
        return { ok: true };
      }
      case "list": {
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "open_market", now, spotter: event.player, opening: event.post.opening, half: event.post.half });
        if (!reply.ok) return PerpGame.pass(reply);
        const same = this.markets.filter((m) => m.handle.toLowerCase() === event.post.handle.toLowerCase()).length;
        const ticker = event.post.handle.toUpperCase() + (same ? `-${same + 1}` : "");
        this.markets.push({ ...event.post, ticker, spotter: event.player, openedAt: now, outcome: "live", settledAt: null, history: [{ now, price: reply.price }] });
        if (event.pending !== undefined) this.pending = this.pending.filter((p) => p.id !== event.pending);
        if (event.player !== this.house()) this.tell(event.player, now, `Your post is listed: ${ticker}-USDC is open. Spotter bonus paid.`);
        return { ok: true, market: reply.market, price: reply.price };
      }
      case "fund":
      case "defund": {
        const reply = await this.engine.send({ cmd: event.t, now: this.at(event.now), player: event.player, market: event.market, amount: event.amount });
        if (!reply.ok && reply.error === "refused") return refuse(event.t === "fund" ? "You do not have that much play money in your wallet, or that market has ended." : "You cannot take that much out: your bet there needs it as margin.");
        return PerpGame.pass(reply);
      }
      case "cashout": {
        const reply = await this.engine.send({ cmd: "cash_out", now: this.at(event.now), player: event.player, market: event.market });
        if (!reply.ok && reply.error === "refused") return refuse("There is nothing of yours to take out of that market, or you still have a bet open there.");
        return PerpGame.pass(reply);
      }
      case "trade": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live") return refuse("That market is not live.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "trade", now, player: event.player, market: event.market, size: event.size });
        if (!reply.ok) return refuse(reply.error && reply.error !== "refused" ? String(reply.error) : "The engine refused that trade: the margin is short, or the index cannot go that far.");
        this.note(meta, now, reply.price);
        // What changed hands, as the engine reported it: paid by a buyer, received by a seller. The page only shows it.
        this.did(now, event.player, meta.ticker, event.size > 0 ? "bought" : "sold", String(reply.paid ?? "").replace(/^-/, ""));
        return { ...reply, ok: true };
      }
      case "tick": {
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "tick", now });
        if (!reply.ok) return PerpGame.pass(reply);
        let quiet = true;
        for (const row of reply.markets as Array<{ market: number; liquidated: number[]; faded: boolean; upheld: boolean; mark: unknown }>) {
          const meta = this.markets[row.market];
          if (!meta) continue;
          for (const p of row.liquidated) {
            this.did(now, p, meta.ticker, "liquidated");
            quiet = false;
            this.tell(p, now, `Liquidated in ${meta.ticker}-USDC: the index fell past your margin.`);
          }
          if (row.upheld && meta.call) {
            // Nobody disputed the call in time: it stands, and the engine has settled the market at 100.
            quiet = false;
            const players = new Set([meta.call.claimant, ...(await this.seated(row.market, now))]);
            meta.outcome = "real"; this.cameTrue.add(meta.postId);
            meta.settledAt = 100 * POINT;
            meta.evidence = meta.call.evidence;
            this.record.real += 1;
            this.note(meta, now, meta.settledAt);
            for (const p of players) this.tell(p, now, `${meta.ticker}-USDC is REAL: nobody disputed ${this.players[meta.call.claimant]?.name}'s call. Everything there settled at 100.`);
            this.tell(meta.call.claimant, now, `Your call on ${meta.ticker}-USDC stood. Bond back, plus the finder's reward.`);
            meta.call = undefined;
          }
          if (row.faded) {
            quiet = false;
            if (meta.call) {
              for (const p of [meta.call.claimant, meta.call.disputer]) if (p !== undefined) this.tell(p, now, `${meta.ticker}-USDC faded before the call was settled. Your bond is back.`);
              meta.call = undefined;
            }
            meta.outcome = "faded";
            meta.settledAt = row.mark;
            this.record.faded += 1;
            this.note(meta, now, row.mark);
          }
        }
        // The price of every market still live, for its chart.
        const state = await this.engine.send({ cmd: "state", now });
        for (const m of state.markets as Array<{ market: number; price: unknown }>) {
          const meta = this.markets[m.market];
          if (meta?.outcome === "live") this.note(meta, now, m.price);
        }
        return { ok: true, quiet, markets: reply.markets };
      }
      case "rule": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live") return refuse("That market is not live.");
        const now = this.at(event.now);
        const players = await this.seated(event.market, now);
        const reply = await this.engine.send({ cmd: "rule_real", market: event.market, now });
        if (!reply.ok) return refuse("That market cannot be ruled: it has already ended.");
        if (meta.call) {
          // The moderator ruled it real while a call was open: the call stands and the engine paid the caller.
          this.tell(meta.call.claimant, now, `The moderator agreed with your call on ${meta.ticker}-USDC. Bond back, plus the finder's reward${meta.call.disputer === undefined ? "" : " and the disputer's bond"}.`);
          if (meta.call.disputer !== undefined) this.tell(meta.call.disputer, now, `The moderator ruled ${meta.ticker}-USDC real. Your dispute bond went to the caller.`);
          meta.call = undefined;
        }
        meta.outcome = "real"; this.cameTrue.add(meta.postId);
        meta.settledAt = reply.settled_at;
        meta.evidence = event.evidence;
        this.record.real += 1;
        this.note(meta, now, reply.settled_at);
        for (const p of players) this.tell(p, now, `${meta.ticker}-USDC was ruled REAL. Everything there settled at 100.`);
        return { ok: true, market: event.market, settled_at: reply.settled_at };
      }
      case "remove": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live") return refuse("That market is not live.");
        const now = this.at(event.now);
        const players = await this.seated(event.market, now);
        const reply = await this.engine.send({ cmd: "void_market", market: event.market, now });
        if (!reply.ok) return PerpGame.pass(reply);
        if (meta.call) {
          for (const p of [meta.call.claimant, meta.call.disputer]) if (p !== undefined) this.tell(p, now, `${meta.ticker}-USDC was removed before the call was settled. Your bond is back.`);
          meta.call = undefined;
        }
        meta.outcome = "removed";
        meta.settledAt = reply.settled_at;
        this.note(meta, now, reply.settled_at);
        for (const p of players) this.tell(p, now, event.season ? `The season ended. ${meta.ticker}-USDC closed at its price; what you had there is in your wallet.` : `${meta.ticker}-USDC was removed. What you had there is back in your wallet.`);
        return { ok: true, market: event.market, settled_at: reply.settled_at };
      }
      case "call": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live") return refuse("That market is not live.");
        if (meta.call) return refuse("Someone has already called this one real. You can dispute it.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "claim", now, player: event.player, market: event.market });
        if (!reply.ok) return refuse("The engine refused: you need the bond in your wallet.");
        meta.call = { claimant: event.player, evidence: event.evidence };
        this.did(now, event.player, meta.ticker, "called");
        for (const p of await this.seated(event.market, now)) if (p !== event.player) this.tell(p, now, `${this.players[event.player]?.name} called ${meta.ticker}-USDC real. If it is not, dispute it before the window closes, or it settles at 100.`);
        return { ok: true, wallet: reply.wallet, expires_at: (reply.claim as { expires_at: number }).expires_at };
      }
      case "dispute": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live" || !meta.call) return refuse("There is no open call on that market.");
        if (meta.call.disputer !== undefined) return refuse("It is already disputed. The moderator decides.");
        if (meta.call.claimant === event.player) return refuse("You cannot dispute your own call.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "dispute", now, player: event.player, market: event.market });
        if (!reply.ok) return refuse("The engine refused: the window has closed, or you do not have the bond in your wallet.");
        meta.call.disputer = event.player;
        meta.call.counter = event.counter;
        this.tell(meta.call.claimant, now, `${this.players[event.player]?.name} disputed your call on ${meta.ticker}-USDC. The moderator decides.`);
        return { ok: true, wallet: reply.wallet };
      }
      case "notreal": {
        const meta = this.markets[event.market];
        if (!meta || meta.outcome !== "live" || !meta.call) return refuse("There is no open call on that market.");
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "reject_claim", now, market: event.market });
        if (!reply.ok) return PerpGame.pass(reply);
        this.tell(meta.call.claimant, now, `The moderator found your call on ${meta.ticker}-USDC wrong. Your bond is gone.`);
        if (meta.call.disputer !== undefined) this.tell(meta.call.disputer, now, `The moderator agreed with your dispute on ${meta.ticker}-USDC. Both bonds are yours.`);
        meta.call = undefined;
        return { ok: true };
      }
      case "block":
        this.blocked.add(event.author);
        return { ok: true, blocked: event.author };
      case "reset": {
        const now = this.at(event.now);
        const standings = ((await this.engine.send({ cmd: "state", now })).leaderboard as Array<{ player: number; worth: unknown }>) ?? [];
        const reply = await this.engine.send({ cmd: "season_reset" });
        if (!reply.ok) return refuse("A season can only end when every market has ended.");
        const table = standings.filter((r) => r.player !== this.house());
        this.lastSeason = {
          season: this.season,
          podium: table.slice(0, 3).map((r) => ({ name: this.players[r.player]?.name, worth: r.worth })),
          players: table.length,
          rumors: this.markets.length,
          real: this.markets.filter((m) => m.outcome === "real").length,
          burgers: this.markets.filter((m) => m.outcome === "faded").length,
        };
        this.finished.set(this.season, this.lastSeason);
        this.seasonStart = now;
        this.markets = [];
        this.notices.clear();
        this.feed = [];
        this.season += 1;
        return { ok: true, season: this.season };
      }
    }
  }
}
