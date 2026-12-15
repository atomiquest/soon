// The game around the engine: who the players are, which post each market follows, when to feed readings,
// and the rules the engine does not know (who may be posted about, the judge, submission limits).
//
// This file never computes a price, a balance, a margin or a payout. Every such number comes from an engine
// reply and is passed on unchanged. The only arithmetic here is on time.
import { appendFileSync, existsSync, mkdirSync, readFileSync, renameSync } from "node:fs";
import { join } from "node:path";
import { randomBytes } from "node:crypto";
import { Engine } from "./engine.ts";
import type { Reply } from "./engine.ts";
import type { Counters } from "./fixtures.ts";
import { judge, opens, refusalText } from "./judge.ts";
import type { Model } from "./judge.ts";
import { testPosts } from "./sources.ts";
import type { PostSource } from "./sources.ts";

/** Bump whenever a change to the Lean rules, the test posts or the events would make an old game replay
 *  differently. An older saved game is then set aside instead of replayed. */
export const RULES_VERSION = 3;

export const MAX_LIVE_MARKETS = 20;
export const MAX_SUBMISSIONS_PER_HOUR = 3;
export const MIN_FOLLOWERS = 100_000;
export const MAX_POST_AGE = 2 * 3600;
/** Where the game clock starts. The engine records a post as published at `now - age` and cannot go below
 *  zero, so on a clock younger than the post the post would look newer than it is, and its pace (heat) too
 *  high. Starting past the oldest post the game accepts keeps every age exact. */
export const CLOCK_START = MAX_POST_AGE + 3600;
/** A season is one week of game time. */
export const SEASON_SECONDS = 7 * 24 * 3600;

type MarketInfo = { source: string; postId: string; ticker: string; label: string; data: string; author: string; authorId: string; vagueness: number | null; link?: string; text?: string };

/** What the judge said about a post waiting for the moderator. Advice only: the moderator decides. */
type Advice = { qualifies: boolean; vagueness: number; reason: string };
/** A post a player sent in, waiting for the moderator. */
type Pending = { id: number; player: number; at: number; handle: string; postId: string; counters: Counters; minutesOld: number; text?: string; advice?: Advice };
export const MAX_PENDING = 30;
/** Markets the moderator adds directly are opened by this house player. The name cannot be signed up for
 *  (sign-up names have no emoji), its token is never given out, and it is left off the leaderboard. */
export const HOUSE_NAME = "S\u{1F440}N";
/** A post nobody decided on is dropped after this long. */
export const PENDING_SECONDS = 6 * 3600;

/** A link to a post on X: the handle and the post's id. Nothing else is accepted as a player's own post. */
const X_LINK = /^https:\/\/(?:www\.|mobile\.)?(?:x|twitter)\.com\/([A-Za-z0-9_]{1,15})\/status\/(\d{5,25})(?:[/?#].*)?$/;
const MAX_COUNT = 100_000_000;
/** When a post was made, in seconds since 1970. X builds a post's id from the time it was posted, so the age
 *  comes from the link itself: nobody has to count minutes, and nobody can make a post look newer. */
export const postTime = (id: string): number => Math.floor((Number(BigInt(id) >> 22n) + 1288834974657) / 1000);
const validCounters = (c: Counters): boolean => [c.replies, c.reposts, c.quotes].every((n) => Number.isSafeInteger(n) && n >= 0 && n <= MAX_COUNT);

// Everything that changes the game is one of these, appended to the log once it has succeeded. Posts and
// counters are stored in the event, so a replay never asks a source again.
type Event =
  | { t: "signup"; name: string; token: string }
  | { t: "open"; player: number; now: number; age: number; info: MarketInfo; counters: Counters; pending?: number }
  | { t: "pending"; now: number; post: Pending }
  | { t: "reject"; id: number; now: number }
  | { t: "fund" | "defund"; player: number; market: number; amount: number; now: number }
  | { t: "cashout"; player: number; market: number; now: number }
  | { t: "trade"; player: number; market: number; size: number; now: number }
  | { t: "tick"; now: number; readings: Array<[number, Counters]> }
  | { t: "report"; player: number; market: number; now: number; counters: Counters }
  | { t: "remove"; market: number; now: number }
  | { t: "block"; author: string }
  | { t: "reset"; now?: number };

type MarketMeta = MarketInfo & {
  spotter: number;
  openedAt: number;
  closesAt: number;
  closed: boolean;
  removed: boolean;
  finalHeat: unknown;
  history: Array<{ now: number; heat: unknown; by?: string }>;
};

export type Result = { ok: true; [key: string]: unknown } | { ok: false; error: string };

const refuse = (error: string): Result => ({ ok: false, error });

export type Options = { sources?: PostSource[]; judgeModel?: Model; manualPosts?: boolean; moderated?: boolean; onSaved?: () => void; wallClock?: () => number };

export class Game {
  private engine: Engine;
  private logPath: string;
  private sources: PostSource[];
  private judgeModel?: Model;
  private manualPosts: boolean;
  private lastReport = new Map<string, number>();
  private moderated: boolean;
  private onSaved?: () => void;
  private wallClock: () => number;
  /** When this game began, in seconds since 1970: lets real time carry on across a restart or a sleep. */
  epoch = 0;
  private pending: Pending[] = [];
  private pendingSeen = 0;
  private players: Array<{ name: string; token: string }> = [];
  private byToken = new Map<string, number>();
  private markets: MarketMeta[] = [];
  private blocked = new Set<string>();
  private attempts = new Map<number, number[]>();
  /** What happened to each player while they were not looking. Rebuilt from the log on restart. */
  private notices = new Map<number, Array<{ now: number; text: string }>>();
  season = 1;
  lastNow = 0;
  private seasonStart = 0;
  private lastSeason: { season: number; podium: Array<{ name: string | undefined; worth: unknown }> } | null = null;

  private constructor(engine: Engine, logPath: string, options: Options) {
    this.engine = engine;
    this.logPath = logPath;
    this.sources = options.sources ?? [testPosts];
    this.judgeModel = options.judgeModel;
    this.manualPosts = options.manualPosts ?? false;
    this.moderated = options.moderated ?? false;
    this.onSaved = options.onSaved;
    this.wallClock = options.wallClock ?? (() => Math.floor(Date.now() / 1000));
  }

  /** Start the engine and replay the saved events, so the game is where it was. */
  static async open(dataDir: string, binary: string, options: Options = {}): Promise<Game> {
    mkdirSync(dataDir, { recursive: true });
    const game = new Game(new Engine(binary), join(dataDir, "events.jsonl"), options);
    const first = (line: string | undefined): { t?: string; v?: number; epoch?: number } => {
      try {
        return JSON.parse(line ?? "") as { t?: string; v?: number; epoch?: number };
      } catch {
        return {};
      }
    };
    if (existsSync(game.logPath)) {
      const lines = readFileSync(game.logPath, "utf8").split("\n").filter((l) => l.trim());
      const head = first(lines[0]);
      if (head.t !== "rules" || head.v !== RULES_VERSION) {
        // A game is restored by replaying its events through the rules. When the rules change, an old game
        // would come out different, or stop halfway. Keep the old log aside and start a new game.
        const aside = join(dataDir, `events.before-rules-${RULES_VERSION}.${Date.now()}.jsonl`);
        renameSync(game.logPath, aside);
        console.warn(`The saved game was played under older rules. It is kept at ${aside}; a new game starts.`);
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
      game.onSaved?.();
    }
    return game;
  }

  stop(): void {
    this.engine.stop();
  }

  playerOf(token: string | undefined): number | undefined {
    return token === undefined ? undefined : this.byToken.get(token);
  }

  // ---- what players, admins and the timer can do ----

  signup(name: string): Promise<Result> {
    const clean = name.trim().slice(0, 24);
    if (!/^[\p{L}\p{N}_ .-]{2,24}$/u.test(clean)) return Promise.resolve(refuse("Names are 2 to 24 letters, digits, spaces, dots, dashes or underscores."));
    if (this.players.some((p) => p.name.toLowerCase() === clean.toLowerCase())) return Promise.resolve(refuse("That name is taken."));
    return this.apply({ t: "signup", name: clean, token: randomBytes(24).toString("hex") });
  }

  /** A player submits a link. Every rule of the plan is checked here, in order, before a market opens. */
  async submit(player: number, link: string, now: number): Promise<Result> {
    if (now >= this.seasonStart + SEASON_SECONDS) return refuse("This season is over. The next one starts when the last markets close.");
    const recent = (this.attempts.get(player) ?? []).filter((t) => t > now - 3600);
    if (recent.length >= MAX_SUBMISSIONS_PER_HOUR) return refuse("You can submit 3 posts an hour. Try again later.");
    this.attempts.set(player, [...recent, now]);

    let found: { source: PostSource; post: NonNullable<Awaited<ReturnType<PostSource["lookup"]>>> } | undefined;
    for (const source of this.sources) {
      const post = await source.lookup(link.trim().slice(0, 300)).catch(() => undefined);
      if (post) {
        found = { source, post };
        break;
      }
    }
    if (!found) return refuse("That link is not a post we can read.");
    const { source, post } = found;

    if (this.blocked.has(post.author.id)) return refuse("Posts from that account cannot be submitted.");
    if (post.author.followers < MIN_FOLLOWERS) return refuse("Only posts from accounts with at least 100,000 followers.");
    if (post.isReply) return refuse("Replies cannot be submitted, only top-level posts.");
    if (post.ageSeconds > MAX_POST_AGE) return refuse("That post is more than 2 hours old.");
    if (this.markets.some((m) => !m.closed && m.source === source.name && m.postId === post.id)) return refuse("That post already has a market.");
    if (this.markets.filter((m) => !m.closed).length >= MAX_LIVE_MARKETS) return refuse("20 markets are live. Wait for one to close.");

    const fixed = source.verdictFor?.(post.id);
    if (!fixed && !this.judgeModel) return refuse("The judge is not connected yet, so real posts cannot open markets.");
    const verdict = fixed ?? (await judge(post.text, this.judgeModel as Model));
    if (!opens(verdict)) return refuse(refusalText(verdict));

    const counters = await source.counters(post.id, 0).catch(() => undefined);
    if (!counters) return refuse("That post's numbers cannot be read right now. Try again.");
    const info: MarketInfo = { source: source.name, postId: post.id, ticker: post.ticker, label: post.label, data: post.data, author: post.author.handle, authorId: post.author.id, vagueness: verdict.vagueness };
    return this.apply({ t: "open", player, now, age: post.ageSeconds, info, counters });
  }

  /**
   * A player adds a post themselves: its link, the numbers they see on it, and how old it is. No API is
   * involved; everything here is the player's word, which is why other players can correct the numbers and an
   * admin can remove the market. If a judge is connected and the text was given, the judge still decides.
   */
  async submitOwn(player: number, post: { link: string; counters: Counters; minutesOld?: number; text?: string; bigAccount: boolean }, now: number): Promise<Result> {
    if (!this.manualPosts) return refuse("Adding your own posts is turned off here.");
    if (now >= this.seasonStart + SEASON_SECONDS) return refuse("This season is over. The next one starts when the last markets close.");
    const recent = (this.attempts.get(player) ?? []).filter((t) => t > now - 3600);
    if (recent.length >= MAX_SUBMISSIONS_PER_HOUR) return refuse("You can submit 3 posts an hour. Try again later.");
    this.attempts.set(player, [...recent, now]);

    const match = X_LINK.exec(post.link.trim());
    if (!match) return refuse("Paste a link to a post on X, like https://x.com/name/status/123...");
    const [, handle, id] = match;
    const authorId = `manual:${handle.toLowerCase()}`;
    if (this.blocked.has(authorId)) return refuse("Posts from that account cannot be submitted.");
    if (!post.bigAccount) return refuse("Only posts from big public accounts (100,000 followers or more). Tick the box if this is one.");
    // With a moderator, the player sends the link only: the numbers and the age are the moderator's to enter.
    if (!this.moderated) {
      if (!validCounters(post.counters)) return refuse("Replies, reposts and quotes must be whole numbers.");
    }
    // With a moderator the age always comes from the link; whatever the player states is ignored.
    const aged = this.ageOf(id, this.moderated ? undefined : post.minutesOld);
    if ("error" in aged) return refuse(aged.error);
    if (this.markets.some((m) => !m.closed && m.postId === id)) return refuse("That post already has a market.");
    const waiting = this.waiting(now);
    if (waiting.some((p) => p.postId === id)) return refuse("That post is already waiting for the moderator.");
    if (this.markets.filter((m) => !m.closed).length >= MAX_LIVE_MARKETS) return refuse("20 markets are live. Wait for one to close.");
    if (this.moderated && waiting.length >= MAX_PENDING) return refuse("The moderator's queue is full. Try again later.");

    const text = post.text?.trim().slice(0, 600) || undefined;
    let vagueness: number | null = null;
    let advice: Advice | undefined;
    if (this.judgeModel && text) {
      const verdict = await judge(text, this.judgeModel);
      // Off-limits topics are refused outright. Otherwise, with a moderator, the judge only advises.
      if (verdict.off_limits.length > 0 || (!this.moderated && !opens(verdict))) return refuse(refusalText(verdict));
      vagueness = verdict.vagueness;
      advice = { qualifies: opens(verdict), vagueness: verdict.vagueness, reason: verdict.reason };
    }
    if (this.moderated) {
      const id_ = this.pendingSeen;
      const sent = await this.apply({ t: "pending", now, post: { id: id_, player, at: now, handle, postId: id, counters: { replies: 0, reposts: 0, quotes: 0 }, minutesOld: 0, text, advice } });
      return sent.ok ? { ok: true, pending: true } : sent;
    }
    const info: MarketInfo = { source: "manual", postId: id, ticker: handle.toUpperCase(), label: `A post by @${handle}`, data: "numbers typed in by players", author: handle, authorId, vagueness, link: `https://x.com/${handle}/status/${id}`, text };
    return this.apply({ t: "open", player, now, age: aged.age, info, counters: post.counters });
  }

  /** A post's age in seconds: read from its id, unless the caller states it in minutes (tests, old clients). */
  private ageOf(postId: string, minutesOld?: number): { age: number } | { error: string } {
    if (minutesOld !== undefined) {
      if (!Number.isSafeInteger(minutesOld) || minutesOld < 0) return { error: "How many minutes ago was it posted?" };
      if (minutesOld * 60 > MAX_POST_AGE) return { error: "That post is more than 2 hours old." };
      return { age: minutesOld * 60 };
    }
    const age = this.wallClock() - postTime(postId);
    if (age < -300) return { error: "That link does not point to a real post." };
    if (age > MAX_POST_AGE) return { error: `That post is more than 2 hours old (posted ${age < 172800 ? `${Math.floor(age / 3600)} h ${Math.floor((age % 3600) / 60)} min` : `${Math.floor(age / 86400)} days`} ago).` };
    return { age: Math.max(0, age) };
  }

  private waiting(now: number): Pending[] {
    return this.pending.filter((p) => p.at + PENDING_SECONDS > now);
  }

  /** The moderator's queue: every post waiting, with the numbers the player gave and the judge's advice. */
  queue(now: number): Record<string, unknown> {
    return {
      ok: true,
      queue: this.waiting(now).map((p) => ({ id: p.id, by: this.players[p.player]?.name, link: `https://x.com/${p.handle}/status/${p.postId}`, handle: p.handle, sent_minutes_ago: Math.floor((now - p.at) / 60), posted_minutes_ago: Math.max(0, Math.floor((this.wallClock() - postTime(p.postId)) / 60)), text: p.text ?? null, advice: p.advice ?? null })),
    };
  }

  /** The moderator opens the market, entering the numbers and the age they see on the post themselves. */
  async approve(id: number, seen: { counters: Counters; minutesOld?: number }, now: number): Promise<Result> {
    const p = this.waiting(now).find((q) => q.id === id);
    if (!p) return refuse("That post is not waiting any more.");
    const used = seen.counters;
    if (!validCounters(used)) return refuse("Replies, reposts and quotes must be whole numbers.");
    const aged = this.ageOf(p.postId, seen.minutesOld);
    if ("error" in aged) return refuse(aged.error);
    if (this.blocked.has(`manual:${p.handle.toLowerCase()}`)) return refuse("Posts from that account cannot be submitted.");
    if (this.markets.some((m) => !m.closed && m.postId === p.postId)) return refuse("That post already has a market.");
    if (this.markets.filter((m) => !m.closed).length >= MAX_LIVE_MARKETS) return refuse("20 markets are live. Wait for one to close.");
    const info: MarketInfo = { source: "manual", postId: p.postId, ticker: p.handle.toUpperCase(), label: `A post by @${p.handle}`, data: "numbers entered by the moderator from the post", author: p.handle, authorId: `manual:${p.handle.toLowerCase()}`, vagueness: p.advice?.vagueness ?? null, link: `https://x.com/${p.handle}/status/${p.postId}`, text: p.text };
    return this.apply({ t: "open", player: p.player, now, age: aged.age, info, counters: used, pending: id });
  }

  reject(id: number, now: number): Promise<Result> {
    if (!this.waiting(now).some((q) => q.id === id)) return Promise.resolve(refuse("That post is not waiting any more."));
    return this.apply({ t: "reject", id, now });
  }

  /** Any player can update the numbers of a post that players added. A counter never goes down. */
  report(player: number, market: number, counters: Counters, now: number): Promise<Result> {
    const meta = this.markets[market];
    if (!meta || meta.closed) return Promise.resolve(refuse("That market is not live."));
    if (meta.source !== "manual") return Promise.resolve(refuse("This market's numbers are not entered by players."));
    if (this.moderated) return Promise.resolve(refuse("Only the moderator updates the numbers here."));
    if (!validCounters(counters)) return Promise.resolve(refuse("Replies, reposts and quotes must be whole numbers."));
    const key = `${player}:${market}`;
    if ((this.lastReport.get(key) ?? -Infinity) > now - 60) return Promise.resolve(refuse("You just updated this one. Wait a minute."));
    this.lastReport.set(key, now);
    return this.apply({ t: "report", player, market, now, counters });
  }

  private house(): number {
    return this.players.findIndex((p) => p.name === HOUSE_NAME);
  }

  /** The moderator adds a post directly: no queue, no player involved, no spotter bonus to anyone playing. */
  async addByModerator(post: { link: string; counters: Counters; minutesOld?: number; text?: string }, now: number): Promise<Result> {
    if (now >= this.seasonStart + SEASON_SECONDS) return refuse("This season is over. The next one starts when the last markets close.");
    const match = X_LINK.exec(post.link.trim());
    if (!match) return refuse("Paste a link to a post on X, like https://x.com/name/status/123...");
    const [, handle, id] = match;
    const authorId = `manual:${handle.toLowerCase()}`;
    if (this.blocked.has(authorId)) return refuse("Posts from that account cannot be submitted.");
    if (!validCounters(post.counters)) return refuse("Replies, reposts and quotes must be whole numbers.");
    const aged = this.ageOf(id, post.minutesOld);
    if ("error" in aged) return refuse(aged.error);
    if (this.markets.some((m) => !m.closed && m.postId === id)) return refuse("That post already has a market.");
    if (this.waiting(now).some((p) => p.postId === id)) return refuse("A player already sent that post. Approve it in the queue instead.");
    if (this.markets.filter((m) => !m.closed).length >= MAX_LIVE_MARKETS) return refuse("20 markets are live. Wait for one to close.");
    if (this.house() < 0) {
      const made = await this.apply({ t: "signup", name: HOUSE_NAME, token: randomBytes(24).toString("hex") });
      if (!made.ok) return made;
    }
    const info: MarketInfo = { source: "manual", postId: id, ticker: handle.toUpperCase(), label: `A post by @${handle}`, data: "numbers entered by the moderator from the post", author: handle, authorId, vagueness: null, link: `https://x.com/${handle}/status/${id}`, text: post.text?.trim().slice(0, 600) || undefined };
    return this.apply({ t: "open", player: this.house(), now, age: aged.age, info, counters: post.counters });
  }

  /** The moderator updates a market's numbers from the post. A counter never goes down. */
  moderatorReport(market: number, counters: Counters, now: number): Promise<Result> {
    const meta = this.markets[market];
    if (!meta || meta.closed) return Promise.resolve(refuse("That market is not live."));
    if (meta.source !== "manual") return Promise.resolve(refuse("This market's numbers are read automatically."));
    if (!validCounters(counters)) return Promise.resolve(refuse("Replies, reposts and quotes must be whole numbers."));
    return this.apply({ t: "report", player: -1, market, now, counters });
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

  /** Read every live market's post, then feed the readings, liquidate, and close what has ended. */
  async tick(now: number): Promise<Result> {
    const readings: Array<[number, Counters]> = [];
    for (const [k, meta] of this.markets.entries()) {
      if (meta.closed || now >= meta.closesAt) continue;
      const source = this.sources.find((s) => s.name === meta.source);
      const counters = await source?.counters(meta.postId, now - meta.openedAt).catch(() => undefined);
      // A reading that cannot be had is skipped: the market keeps its last heat. Nothing is invented.
      if (counters) readings.push([k, counters]);
    }
    const result = await this.apply({ t: "tick", now, readings });
    // A season ends by itself: a week after it began, as soon as no market is still running.
    if (result.ok && now >= this.seasonStart + SEASON_SECONDS && this.players.length > 0 && this.markets.every((m) => m.closed)) {
      const ended = await this.apply({ t: "reset", now });
      if (ended.ok) return { ...result, season_ended: this.season - 1 };
    }
    return result;
  }

  /** An admin takes a market down. Everyone is paid what their seat is worth at that moment. */
  remove(market: number, now: number): Promise<Result> {
    return this.apply({ t: "remove", market, now });
  }
  /** An admin stops an account's posts from being submitted. Its live markets are not touched. */
  block(author: string): Promise<Result> {
    const id = author.trim().slice(0, 100);
    return id ? this.apply({ t: "block", author: id }) : Promise.resolve(refuse("Which account?"));
  }
  /** End the season now (an admin, or the weekly timer). Only when every market is closed. */
  reset(now: number = this.lastNow): Promise<Result> {
    return this.apply({ t: "reset", now });
  }

  /** Everything the web app shows. Engine numbers are passed through untouched. */
  async view(now: number, player?: number): Promise<Record<string, unknown>> {
    const at = Math.max(now, this.lastNow);
    const state = await this.engine.send({ cmd: "state", now: at });
    const engineMarkets = state.markets as Array<Record<string, unknown>>;
    const markets = this.markets.map((meta, k) => ({
      ...(engineMarkets[k] ?? {}),
      ticker: meta.ticker,
      label: meta.label,
      data: meta.data,
      author: meta.author,
      author_id: meta.authorId,
      link: meta.link,
      text: meta.text,
      manual: meta.source === "manual",
      spotter: this.players[meta.spotter]?.name,
      vagueness: meta.vagueness,
      removed: meta.removed,
      final_heat: meta.finalHeat,
      history: meta.history,
      seats: ((engineMarkets[k]?.seats as Array<Record<string, unknown>>) ?? []).map((s) => ({ ...s, name: this.players[s.player as number]?.name })),
    }));
    const leaderboard = (state.leaderboard as Array<{ player: number; worth: unknown }>).filter((row) => row.player !== this.house()).map((row) => ({ ...row, name: this.players[row.player]?.name }));
    const wallets = state.wallets as unknown[];
    const live = (source: string, link: string) => this.markets.some((m) => !m.closed && m.source === source && `${source}:${m.postId}` === link);
    return {
      now: at,
      season: this.season,
      season_ends_at: this.seasonStart + SEASON_SECONDS,
      last_season: this.lastSeason,
      play_money: true,
      markets,
      leaderboard,
      me: player === undefined ? null : { player, name: this.players[player]?.name, wallet: wallets[player], notices: (this.notices.get(player) ?? []).slice().reverse(), waiting: this.waiting(at).filter((p) => p.player === player).map((p) => ({ handle: p.handle, link: `https://x.com/${p.handle}/status/${p.postId}` })) },
      posts: this.sources.flatMap((s) => (s.list?.() ?? []).map((p) => ({ ...p, live: live(s.name, p.link) }))),
      // Whether a player can paste a link to a real post: needs a source beyond the test posts, and a judge.
      real_posts: this.sources.some((s) => !s.list) && this.judgeModel !== undefined,
      // Whether players can add posts themselves, typing the numbers in.
      own_posts: this.manualPosts,
      // Whether a post a player adds waits for a moderator before its market opens.
      moderated: this.moderated,
    };
  }

  private tell(player: number, now: number, text: string): void {
    const list = this.notices.get(player) ?? [];
    list.push({ now, text });
    this.notices.set(player, list.slice(-20));
  }

  /** Everyone with a seat at a market, from the engine's own state. */
  private async seated(market: number, now: number): Promise<number[]> {
    const state = await this.engine.send({ cmd: "state", now });
    const seats = ((state.markets as Array<Record<string, unknown>>)[market]?.seats as Array<{ player: number }>) ?? [];
    return seats.map((s) => s.player);
  }

  // ---- one path for every change, live or replayed ----

  private async apply(event: Event, replaying = false): Promise<Result> {
    const result = await this.run(event);
    if (result.ok && !replaying) {
      appendFileSync(this.logPath, JSON.stringify(event) + "\n");
      this.onSaved?.();
    }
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
      case "open": {
        const now = this.at(event.now);
        const reply = await this.engine.send({ cmd: "open_market", now, age: event.age, spotter: event.player, ...event.counters });
        if (!reply.ok) return Game.pass(reply);
        const state = await this.engine.send({ cmd: "state", now });
        const opened = (state.markets as Array<Record<string, unknown>>)[reply.market as number];
        this.markets.push({
          ...event.info,
          spotter: event.player,
          openedAt: opened.opened_at as number,
          closesAt: opened.closes_at as number,
          closed: false,
          removed: false,
          finalHeat: null,
          history: [{ now, heat: reply.heat }],
        });
        if (event.pending !== undefined) this.pending = this.pending.filter((p) => p.id !== event.pending);
        this.tell(event.player, now, event.pending !== undefined ? `The moderator approved your post: $SOON-${event.info.ticker} is open. Spotter bonus paid.` : `You opened $SOON-${event.info.ticker}. Spotter bonus paid.`);
        return { ok: true, market: reply.market, heat: reply.heat, vagueness: event.info.vagueness };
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
        for (const [k, counters] of event.readings) {
          const meta = this.markets[k];
          if (!meta || meta.closed) continue;
          const reading = await this.engine.send({ cmd: "record", market: k, now, ...counters });
          if (reading.ok) meta.history.push({ now, heat: reading.heat });
          const sweep = await this.engine.send({ cmd: "liquidate", market: k, now });
          if (sweep.ok && (sweep.liquidated as number[]).length > 0) {
            liquidated.push({ market: k, players: sweep.liquidated });
            for (const p of sweep.liquidated as number[]) this.tell(p, now, `Liquidated in $SOON-${meta.ticker}: the heat moved against you past your margin.`);
          }
        }
        for (const [k, meta] of this.markets.entries()) {
          if (meta.closed || now < meta.closesAt) continue;
          const players = await this.seated(k, now);
          const end = await this.engine.send({ cmd: "close_market", market: k, now });
          if (end.ok) {
            for (const p of players) this.tell(p, now, `$SOON-${meta.ticker} closed. What you had there is back in your wallet.`);
            meta.closed = true;
            meta.finalHeat = end.final_heat;
            meta.history.push({ now: meta.closesAt, heat: end.final_heat });
            closed.push(k);
          }
        }
        return { ok: true, now, liquidated, closed };
      }
      case "report": {
        const meta = this.markets[event.market];
        if (!meta || meta.closed) return refuse("That market is not live.");
        const now = this.at(event.now);
        const reading = await this.engine.send({ cmd: "record", market: event.market, now, ...event.counters });
        if (!reading.ok) return Game.pass(reading);
        meta.history.push({ now, heat: reading.heat, by: event.player < 0 ? "the moderator" : this.players[event.player]?.name });
        const sweep = await this.engine.send({ cmd: "liquidate", market: event.market, now });
        if (sweep.ok) for (const p of sweep.liquidated as number[]) this.tell(p, now, `Liquidated in $SOON-${meta.ticker}: the heat moved against you past your margin.`);
        return { ok: true, heat: reading.heat, liquidated: sweep.liquidated ?? [] };
      }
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
        this.tell(p.player, now, `The moderator did not approve your post by @${p.handle}.`);
        return { ok: true };
      }
      case "remove": {
        const meta = this.markets[event.market];
        if (!meta || meta.closed) return refuse("That market is not live.");
        const now = this.at(event.now);
        const players = await this.seated(event.market, now);
        const reply = await this.engine.send({ cmd: "void_market", market: event.market, now });
        if (!reply.ok) return Game.pass(reply);
        for (const p of players) this.tell(p, now, `$SOON-${meta.ticker} was removed. What you had there is back in your wallet.`);
        meta.closed = true;
        meta.removed = true;
        meta.finalHeat = reply.settled_at;
        meta.history.push({ now, heat: reply.settled_at });
        return { ok: true, market: event.market, settled_at: reply.settled_at };
      }
      case "block":
        this.blocked.add(event.author);
        return { ok: true, blocked: event.author };
      case "reset": {
        const now = this.at(event.now ?? this.lastNow);
        // The final standings, straight from the engine, before the wallets are reset.
        const standings = ((await this.engine.send({ cmd: "state", now })).leaderboard as Array<{ player: number; worth: unknown }>) ?? [];
        const reply = await this.engine.send({ cmd: "season_reset" });
        if (!reply.ok) return refuse("A season can only end when every market is closed.");
        this.lastSeason = { season: this.season, podium: standings.filter((r) => r.player !== this.house()).slice(0, 3).map((r) => ({ name: this.players[r.player]?.name, worth: r.worth })) };
        this.seasonStart = now;
        this.markets = [];
        this.notices.clear();
        this.season += 1;
        return { ok: true, season: this.season };
      }
    }
  }
}
