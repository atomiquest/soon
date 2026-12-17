// A fuzzer through the real soon-perp binary: random players doing random legal and illegal things, with
// what must always hold checked after every step from the engine's own `state`.
//
//   node scripts/fuzz-perp.ts                      one run of 3,000 steps, seed 1      (from server/)
//   node scripts/fuzz-perp.ts --seed 7 --steps 5000 --runs 20
//   node scripts/fuzz-perp.ts --binary path/to/soon-perp     another build of the binary
//   node scripts/fuzz-perp.ts --seed 7 --out fail.in         write the commands of a failing run
//   node scripts/fuzz-perp.ts --check some.in                run a file of commands through the same checks
//   node scripts/fuzz-perp.ts --reduce fail.in --out small.in    shorten a failing file while it still fails
//
// A run is decided by its seed alone, so a failure can be replayed. Exit code 1 if any check failed.
// The checks are listed in `check` below. This file computes nothing the game shows; it only adds up what the
// engine reports and compares.
import { spawn } from "node:child_process";
import type { ChildProcessWithoutNullStreams } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { parseReply } from "../src/engine.ts";
import { perpBinary } from "../src/perpgame.ts";

type Cmd = Record<string, unknown>;
type Any = Record<string, any>;

/** One soon-perp process, spoken to line by line. Keeps the raw reply text too. */
class Proc {
  private proc: ChildProcessWithoutNullStreams;
  private buffer = "";
  private waiting: Array<(line: string) => void> = [];
  constructor(binary: string) {
    this.proc = spawn(binary, [], { stdio: ["pipe", "pipe", "pipe"] });
    this.proc.stdout.setEncoding("utf8");
    this.proc.stdout.on("data", (chunk: string) => {
      this.buffer += chunk;
      let end: number;
      while ((end = this.buffer.indexOf("\n")) >= 0) {
        const line = this.buffer.slice(0, end).replace(/\r$/, "");
        this.buffer = this.buffer.slice(end + 1);
        this.waiting.shift()?.(line);
      }
    });
    this.proc.on("error", (e) => { console.error(`cannot start soon-perp at ${binary}: ${e.message}`); process.exit(2); });
  }
  raw(command: Cmd | string): Promise<string> {
    return new Promise((resolve) => {
      this.waiting.push(resolve);
      this.proc.stdin.write((typeof command === "string" ? command : JSON.stringify(command)) + "\n");
    });
  }
  async send(command: Cmd | string): Promise<Any> { return parseReply(await this.raw(command)) as Any; }
  stop(): void { this.proc.stdin.end(); this.proc.kill(); }
}

const big = (v: unknown): bigint => BigInt(v as string | number);
const U = 1_000_000;

/** What must hold in any state the engine reports. Returns the first thing that does not, or undefined. */
function check(s: Any): string | undefined {
  if (s.ok !== true) return `state was not answered: ${s.error}`;
  if (s.conserved !== true) return "the engine reports conserved=false";
  if (s.balanced !== true) return "the engine reports balanced=false";
  const wallets = (s.wallets as unknown[]).map(big);
  for (let p = 0; p < wallets.length; p++) if (wallets[p]! < 0n) return `player ${p} has a negative wallet: ${wallets[p]}`;
  let vaults = 0n;
  const seatWorth = new Map<number, bigint>();
  for (const m of s.markets as Any[]) {
    const k = m.market;
    vaults += big(m.vault);
    const seats = m.seats as Any[];
    const seen = new Set<number>();
    let sum = 0n;
    for (const seat of seats) {
      if (seen.has(seat.player)) return `market ${k}: player ${seat.player} has two seats`;
      seen.add(seat.player);
      if (seat.player >= wallets.length) return `market ${k}: a seat belongs to player ${seat.player}, who does not exist`;
      sum += big(seat.pos);
      if (big(seat.capital) < 0n) return `market ${k}: player ${seat.player} has negative capital`;
      if (big(seat.pos) < 0n && big(seat.equity_at_100) < 0n) return `market ${k}: player ${seat.player} is short ${seat.pos} and would owe ${seat.equity_at_100} at 100 (not covered)`;
      const e = big(seat.equity);
      seatWorth.set(seat.player, (seatWorth.get(seat.player) ?? 0n) + (e > 0n ? e : 0n));
    }
    if (m.settled) {
      if (seats.length > 0) return `market ${k} is settled and still has ${seats.length} seats`;
      if (big(m.vault) !== 0n) return `market ${k} is settled and still holds ${m.vault}`;
      continue;
    }
    const floored = big(m.floored ?? 0);
    if (big(m.net) !== sum + floored) return `market ${k}: net is ${m.net} but the seats hold ${sum}${m.floored === undefined ? "" : ` and ${floored} are floored`}`;
    if (m.house && big(m.house.pos) !== -sum) return `market ${k}: the house holds ${m.house.pos} against the seats' ${sum}`;
    const drift = big(m.drift);
    if (drift >= 100n || drift <= -100n) return `market ${k}: the books are off by ${drift} millionths at the mark (drift)`;
    if (m.status === "live") {
      if (big(m.mark) >= 100n * big(U)) return `market ${k} is live with its mark at ${m.mark}`;
      if (big(m.price) > 99n * big(U)) return `market ${k} is live with its price at ${m.price}`;
    }
  }
  const minted = big(s.minted), burned = big(s.burned);
  const total = wallets.reduce((a, b) => a + b, 0n) + vaults + burned;
  if (total !== minted) return `wallets + vaults + burned is ${total} but minted is ${minted}`;
  let owed = 0n;
  for (const c of s.claims as Array<Any | null>) if (c) owed += big(s.bond) * (c.disputer === null ? 1n : 2n);
  if (big(s.held) !== owed) return `the court holds ${s.held} but the open claims' bonds are ${owed}`;
  const board = s.leaderboard as Any[];
  if (board.length !== wallets.length) return `the leaderboard has ${board.length} rows for ${wallets.length} players`;
  for (const row of board) {
    const want = wallets[row.player]! + (seatWorth.get(row.player) ?? 0n);
    if (big(row.worth) !== want) return `player ${row.player}: the leaderboard says ${row.worth}, the wallet plus seats is ${want}`;
  }
  for (let i = 1; i < board.length; i++) if (big(board[i - 1].worth) < big(board[i].worth)) return "the leaderboard is not in order";
  return undefined;
}

/** Things that must hold between a state and the one after a command. */
function checkStep(before: Any, after: Any, cmd: Cmd, reply: Any): string | undefined {
  if (big(after.minted) < big(before.minted) && cmd.cmd !== "season_reset") return "minted went down";
  if (big(after.burned) < big(before.burned) && cmd.cmd !== "season_reset") return "burned went down";
  if (cmd.cmd === "tick" && reply.ok) {
    for (const m of after.markets as Any[]) if (!m.settled && m.status === "faded") return `market ${m.market} has faded and a tick did not settle it`;
    // Also when a liquidation inside this very tick took the price there: the tick looks at the price after
    // it has liquidated (issue 177; before that, such a market stayed live until the next tick).
    for (const m of after.markets as Any[]) if (!m.settled && m.status === "live" && big(m.price) <= big(U) / 2n) return `market ${m.market} is live after a tick with its price at ${m.price}`;
  }
  return undefined;
}

class Rng {
  private s: number;
  constructor(seed: number) { this.s = (seed * 2654435761 + 1013904223) >>> 0 || 1; }
  next(): number { let x = this.s; x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; this.s = x; return x / 4294967296; }
  int(n: number): number { return Math.floor(this.next() * n); }
  pick<T>(xs: T[]): T { return xs[this.int(xs.length)]!; }
  chance(p: number): boolean { return this.next() < p; }
}

type Failure = { step: number; cmd: Cmd | string; what: string };
type Outcome = { failure?: Failure; log: Array<Cmd | string>; steps: number; accepted: number; kinds: Record<string, [number, number]>; seen: Record<string, number> };

/** Run a list of commands (or generate them) through one process, checking after every step. */
async function run(binary: string, source: { seed: number; steps: number } | { commands: Array<Cmd | string> }): Promise<Outcome> {
  const proc = new Proc(binary);
  const log: Array<Cmd | string> = [], acceptedLog: Array<Cmd | string> = [];
  const kinds: Record<string, [number, number]> = {};
  // How often the run reached the places worth reaching: without these a quiet run proves little.
  const seen: Record<string, number> = { liquidations: 0, fades: 0, "calls that stood": 0, "shorts open": 0, "longs open": 0, "seats in debt": 0, "markets with a write-off": 0, "units floored": 0 };
  let now = 0, accepted = 0;
  let state = await proc.send({ cmd: "state", now });
  let failure: Failure | undefined;
  const fixed = "commands" in source ? source.commands : undefined;
  const rng = new Rng("seed" in source ? source.seed : 0);
  const steps = fixed ? fixed.length : (source as { steps: number }).steps;

  const gen = async (): Promise<Cmd | string> => {
    const players = (state.wallets as unknown[]).length;
    const markets = state.markets as Any[];
    const open = markets.filter((m) => !m.settled);
    const anyPlayer = () => (rng.chance(0.03) ? players + rng.int(3) : rng.int(Math.max(1, players)));
    const anyMarket = () => (rng.chance(0.03) || open.length === 0 ? rng.int(markets.length + 2) : rng.pick(open).market);
    const soon = () => (now += rng.chance(0.6) ? 0 : rng.int(90));
    const roll = rng.next();
    if (players < 3 || roll < 0.03) return players < 14 ? { cmd: "add_player" } : { cmd: "tick", now: soon() };
    if (open.length < 2 || roll < 0.06) {
      if (open.length >= 6) return { cmd: "tick", now: soon() };
      const opening = rng.chance(0.1) ? rng.pick([500001, 600000, 1000000, 99000000, 99000001, 0]) : (1 + rng.int(60)) * U;
      const c: Cmd = { cmd: "open_market", now: soon(), spotter: anyPlayer(), opening };
      if (rng.chance(0.7)) c.half = rng.chance(0.85) ? rng.pick([86400, 259200, 604800]) : rng.pick([1, 60, 3600, 0]);
      if (rng.chance(0.1)) c.slope = rng.pick([0, 1, 8000, 100000, 1000000]);
      return c;
    }
    if (roll < 0.20) {
      const p = anyPlayer();
      const w = Number(big((state.wallets as unknown[])[p] ?? 0));
      const amount = rng.chance(0.08) ? w + 1 + rng.int(1000) : rng.chance(0.15) ? w : Math.floor(w * rng.next() * rng.next());
      return { cmd: "fund", now: soon(), player: p, market: anyMarket(), amount };
    }
    if (roll < 0.62) {
      // A trade: mostly by someone with a seat, in a size the seat's money makes plausible, at up to 3x and beyond.
      const m = open.length ? rng.pick(open) : undefined;
      const seats = (m?.seats as Any[] | undefined) ?? [];
      const seat = seats.length && rng.chance(0.9) ? rng.pick(seats) : undefined;
      const player = seat ? seat.player : anyPlayer();
      const market = m ? m.market : anyMarket();
      let size: number;
      const pos = seat ? Number(big(seat.pos)) : 0;
      const style = rng.next();
      if (seat && pos !== 0 && style < 0.25) size = -pos; // close it
      else if (seat && pos !== 0 && style < 0.35) size = -Math.trunc(pos * rng.next()); // reduce it
      else if (seat && pos !== 0 && style < 0.40) size = -2 * pos; // flip it
      else if (style < 0.45) size = rng.pick([0, 1, -1, 2, -2, 999999, -999999]);
      else if (style < 0.48) size = rng.pick([1, -1]) * rng.pick([10 ** 9, 10 ** 10, 10 ** 12, 10 ** 13]);
      else {
        const equity = seat ? Math.max(0, Number(big(seat.equity))) : 1000 * U;
        const price = Math.max(1, Number(big(m?.price ?? U)));
        const lever = rng.pick([0.2, 0.5, 1, 2, 2.9, 3, 3.1, 4]);
        const long = rng.chance(0.55);
        const units = long ? (equity * lever) / price : equity / Math.max(1, 100 * U - price);
        size = Math.trunc(units * U * (0.5 + rng.next() * 0.6)) * (long ? 1 : -1);
      }
      const c: Cmd = { cmd: "trade", now: soon(), player, market, size };
      // Sometimes ask first: what `quote` says the game would do must be what the game then does.
      if (rng.chance(0.25)) c._quote = true;
      return c;
    }
    if (roll < 0.68) {
      const m = open.length ? rng.pick(open) : undefined;
      const seat = m && (m.seats as Any[]).length ? rng.pick(m.seats as Any[]) : undefined;
      const cap = seat ? Number(big(seat.capital)) : 1000;
      return { cmd: "defund", now: soon(), player: seat ? seat.player : anyPlayer(), market: m ? m.market : anyMarket(), amount: rng.chance(0.2) ? cap : rng.chance(0.1) ? cap + 1 : Math.floor(cap * rng.next()) };
    }
    if (roll < 0.72) {
      const m = open.length ? rng.pick(open) : undefined;
      const seat = m && (m.seats as Any[]).length ? rng.pick(m.seats as Any[]) : undefined;
      return { cmd: "cash_out", now: soon(), player: seat ? seat.player : anyPlayer(), market: m ? m.market : anyMarket() };
    }
    if (roll < 0.76) return { cmd: "claim", now: soon(), player: anyPlayer(), market: anyMarket() };
    if (roll < 0.79) {
      const claimed = (state.claims as Array<Any | null>).map((c, k) => (c ? k : -1)).filter((k) => k >= 0);
      return { cmd: "dispute", now: soon(), player: anyPlayer(), market: claimed.length && rng.chance(0.8) ? rng.pick(claimed) : anyMarket() };
    }
    if (roll < 0.805) {
      const claimed = (state.claims as Array<Any | null>).map((c, k) => (c ? k : -1)).filter((k) => k >= 0);
      return { cmd: "reject_claim", now: soon(), market: claimed.length && rng.chance(0.8) ? rng.pick(claimed) : anyMarket() };
    }
    if (roll < 0.811) return { cmd: "rule_real", now: soon(), market: anyMarket() };
    if (roll < 0.815) return { cmd: "void_market", now: soon(), market: anyMarket() };
    if (roll < 0.817) return { cmd: "season_reset" };
    if (roll < 0.835) return rng.pick<Cmd | string>([{ cmd: "nonsense" }, { cmd: "trade", now }, { cmd: "fund", now, player: -1, market: 0, amount: 5 }, "{not json", { cmd: "trade", now, player: 0, market: 0, size: 1.5 }, { cmd: "open_market", now, spotter: 0 }, { now }, { cmd: "defund", now, player: 0, market: 0, amount: -3 }]);
    if (roll < 0.837) {
      // The end of a season, as the server does it: close everything still open, then reset.
      now += rng.int(600);
      for (const m of open) await step({ cmd: "void_market", now, market: m.market });
      return { cmd: "season_reset", _must: true };
    }
    // A tick, after a stretch of time: usually short, sometimes hours, now and then days.
    const jump = rng.next();
    now += jump < 0.5 ? rng.int(120) : jump < 0.8 ? rng.int(3600) : jump < 0.95 ? rng.int(6 * 3600) : rng.int(3 * 86400);
    return { cmd: "tick", now };
  };

  const step = async (cmd: Cmd | string): Promise<void> => {
    if (failure) return;
    log.push(cmd);
    const fail = (what: string) => { failure ??= { step: log.length, cmd, what }; };
    let wire: Cmd | string = cmd, asked: Any | undefined;
    if (typeof cmd !== "string") {
      if (typeof cmd.now === "number") now = Math.max(now, cmd.now);
      if (cmd._must) wire = { cmd: cmd.cmd };
      if (cmd._quote) {
        const { _quote, cmd: _c, ...rest } = cmd;
        asked = await proc.send({ cmd: "quote", ...rest });
        wire = { ...rest, cmd: "trade" };
      }
    }
    // A ruling pays no long that was under its margin: a ruling and then a tick must leave exactly what a tick
    // and then the ruling leave, at the same moment. (If the ruling paid a long the tick would have liquidated,
    // the two would differ.) Tried in two fresh processes, on the game as it stands before this command.
    if (typeof wire !== "string" && wire.cmd === "rule_real" && typeof wire.now === "number" && typeof wire.market === "number") {
      const a = new Proc(binary), b = new Proc(binary);
      for (const c of acceptedLog) { void a.raw(c); await b.raw(c); }
      void a.raw(wire); void a.raw({ cmd: "tick", now });
      void b.raw({ cmd: "tick", now }); void b.raw(wire);
      const [sa, sb] = [await a.raw({ cmd: "state", now }), await b.raw({ cmd: "state", now })];
      a.stop(); b.stop();
      if (sa !== sb) fail("a ruling and then a tick left a different state than a tick and then the ruling: the ruling paid someone the tick would have liquidated, or the other way round");
    }
    const reply = await proc.send(wire);
    const kind = typeof cmd === "string" ? "garbage" : String(cmd.cmd);
    kinds[kind] ??= [0, 0];
    kinds[kind]![reply.ok ? 0 : 1]++;
    const afterRaw = await proc.raw({ cmd: "state", now });
    const after = parseReply(afterRaw) as Any;
    if (reply.ok) { accepted++; acceptedLog.push(wire); }
    if (reply.ok && Array.isArray(reply.markets) && typeof cmd !== "string" && cmd.cmd === "tick") {
      for (const row of reply.markets as Any[]) { seen.liquidations! += row.liquidated.length; if (row.faded) seen.fades!++; if (row.upheld) seen["calls that stood"]!++; }
    }
    if (after.ok && log.length % 50 === 0) {
      for (const m of after.markets as Any[]) {
        if (m.settled) continue;
        if (big(m.loss_accum) > 0n) seen["markets with a write-off"]!++;
        if (big(m.floored ?? 0) > 0n) seen["units floored"]!++;
        for (const seat of m.seats as Any[]) { const pos = big(seat.pos); if (pos < 0n) seen["shorts open"]!++; if (pos > 0n) seen["longs open"]!++; if (big(seat.equity) < 0n) seen["seats in debt"]!++; }
      }
    }
    if (reply.conserved === false) fail("the reply reports conserved=false");
    else if (reply.balanced === false) fail("the reply reports balanced=false");
    const broken = check(after) ?? checkStep(state, after, typeof cmd === "string" ? {} : cmd, reply);
    if (broken) fail(broken);
    // A refusal changes nothing. (Time may have moved on since the last state was read, so ask again at this moment.)
    if (!failure && !reply.ok) {
      const ok = typeof cmd !== "string" && cmd.cmd === "state";
      if (!ok && JSON.stringify(after) !== JSON.stringify(await beforeAt(now))) fail("a refused command changed the state");
    }
    if (!failure && typeof cmd !== "string" && cmd._must && !reply.ok) fail("every market was closed and the season still could not be reset");
    if (!failure && asked && asked.ok && typeof asked.accepted === "boolean" && asked.accepted !== reply.ok) fail(`quote said accepted=${asked.accepted} and the trade was ${reply.ok ? "accepted" : "refused"}`);
    if (!failure && asked && asked.ok && reply.ok && String(asked.paid) !== String(reply.paid)) fail(`quote said paid=${asked.paid} and the trade paid ${reply.paid}`);
    state = after;
  };

  // The state as it was before the last command, read at a given moment: replay the accepted commands so far
  // (all but a refused last one) in a second process. Used only to compare after a refusal.
  let shadow: Proc | undefined, shadowed = 0;
  const beforeAt = async (at: number): Promise<Any> => {
    shadow ??= new Proc(binary);
    for (; shadowed < acceptedLog.length; shadowed++) await shadow.raw(acceptedLog[shadowed]!);
    return shadow.send({ cmd: "state", now: at });
  };

  for (let i = 0; i < steps && !failure; i++) await step(fixed ? fixed[i]! : await gen());

  // Replaying the accepted commands in a new process gives the same state, to the last character.
  if (!failure) {
    const again = new Proc(binary);
    for (const c of acceptedLog) await again.raw(c);
    const a = await again.raw({ cmd: "state", now }), b = await proc.raw({ cmd: "state", now });
    again.stop();
    if (a !== b) failure = { step: log.length, cmd: "(replay)", what: "replaying the accepted commands gave a different state" };
  }
  shadow?.stop();
  proc.stop();
  return { failure, log, steps: log.length, accepted, kinds, seen };
}

const text = (log: Array<Cmd | string>): string => log.map((c) => (typeof c === "string" ? c : JSON.stringify(c))).join("\n") + "\n";
const parseFile = (path: string): Array<Cmd | string> => readFileSync(path, "utf8").split("\n").filter((l) => l.trim()).map((l) => { try { return JSON.parse(l) as Cmd; } catch { return l; } });

/** Shorten a failing list of commands while it still fails the same check. */
async function reduce(binary: string, commands: Array<Cmd | string>): Promise<Array<Cmd | string>> {
  const first = (await run(binary, { commands })).failure;
  if (!first) throw new Error("that file does not fail");
  const same = async (cs: Array<Cmd | string>) => { const f = (await run(binary, { commands: cs })).failure; return f !== undefined && f.what.replace(/-?\d+/g, "#") === first.what.replace(/-?\d+/g, "#"); };
  let best = commands.slice(0, first.step);
  for (let chunk = Math.ceil(best.length / 2); chunk >= 1; chunk = chunk === 1 ? 0 : Math.ceil(chunk / 2)) {
    for (let i = 0; i < best.length; ) {
      const trial = [...best.slice(0, i), ...best.slice(i + chunk)];
      if (trial.length < best.length && (await same(trial))) best = trial;
      else i += chunk;
    }
  }
  return best;
}

const arg = (name: string): string | undefined => { const i = process.argv.indexOf(`--${name}`); return i >= 0 ? process.argv[i + 1] : undefined; };
const binary = arg("binary") ?? process.env.SOON_PERP_BIN ?? perpBinary();
if (arg("reduce")) {
  const small = await reduce(binary, parseFile(arg("reduce")!));
  const f = (await run(binary, { commands: small })).failure!;
  if (arg("out")) writeFileSync(arg("out")!, text(small));
  console.log(`reduced to ${small.length} commands; it still fails: ${f.what}`);
  process.exit(1);
}
if (arg("check")) {
  const r = await run(binary, { commands: parseFile(arg("check")!) });
  console.log(r.failure ? `FAIL at command ${r.failure.step}: ${r.failure.what}` : `ok   ${r.steps} commands, ${r.accepted} accepted, every check held`);
  process.exit(r.failure ? 1 : 0);
}
const seed0 = Number(arg("seed") ?? 1), steps = Number(arg("steps") ?? 3000), runs = Number(arg("runs") ?? 1);
let failed = 0;
const totals: Record<string, [number, number]> = {};
const reached: Record<string, number> = {};
for (let i = 0; i < runs; i++) {
  const seed = seed0 + i;
  const r = await run(binary, { seed, steps });
  for (const [k, [a, b]] of Object.entries(r.kinds)) { totals[k] ??= [0, 0]; totals[k]![0] += a; totals[k]![1] += b; }
  for (const [k, v] of Object.entries(r.seen)) reached[k] = (reached[k] ?? 0) + v;
  if (r.failure) {
    failed++;
    console.log(`FAIL seed ${seed} at step ${r.failure.step}: ${r.failure.what}`);
    console.log(`     the command: ${typeof r.failure.cmd === "string" ? r.failure.cmd : JSON.stringify(r.failure.cmd)}`);
    if (arg("out")) { writeFileSync(arg("out")!, text(r.log)); console.log(`     commands written to ${arg("out")}`); }
  } else console.log(`ok   seed ${seed}: ${r.steps} steps, ${r.accepted} accepted, every check held, and a replay gave the same state`);
}
console.log(`accepted/refused by kind: ${Object.entries(totals).sort().map(([k, [a, b]]) => `${k} ${a}/${b}`).join(", ")}`);
console.log(`reached: ${Object.entries(reached).map(([k, v]) => `${k} ${v}`).join(", ")} (open positions, debts, write-offs and floored are counted at every 50th step)`);
process.exit(failed ? 1 : 0);
