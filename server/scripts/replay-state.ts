// Replays a saved game the way the server does at start (PerpGame.open) and writes what it ends up as.
// Used by scripts/replay-check.sh to compare two builds of the soon-perp binary on the same saved game.
//   node scripts/replay-state.ts replay <dataDir> <binary> <wallSeconds> <out.json>
//   node scripts/replay-state.ts compare <a.json> <b.json>
// A saved game holds every player's sign-in token. This file never prints or writes an event line: a failed
// replay is reported by the event's number and kind only, and the output holds engine numbers and the public
// page data (what GET /api/state gives a visitor who is not signed in).
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { PerpGame } from "../src/perpgame.ts";

const text = (v: unknown): string => JSON.stringify(v, (_k, x) => (typeof x === "bigint" ? x.toString() : x));

async function replay(dataDir: string, binary: string, wall: number, out: string): Promise<void> {
  const lines = readFileSync(join(dataDir, "events.jsonl"), "utf8").split("\n").filter((l) => l.trim());
  let game: PerpGame;
  try {
    game = await PerpGame.open(dataDir, binary, { wallClock: () => wall });
  } catch (e) {
    // The server's message quotes the event. Say which one it was without quoting it.
    const message = e instanceof Error ? e.message : String(e);
    const at = lines.findIndex((l, i) => i > 0 && message.includes(l));
    let kind = "unknown";
    try {
      kind = String((JSON.parse(lines[at] ?? "{}") as { t?: unknown }).t ?? "unknown");
    } catch {
      kind = "unreadable";
    }
    const reason = /^replay failed at: /.test(message) ? (message.match(/\(([^()]*)\)$/)?.[1] ?? "no reason given") : "the game could not be opened";
    writeFileSync(out, text({ failed: true, events: lines.length - 1, at, kind, reason }));
    console.log(at > 0 ? `replay failed at event ${at} of ${lines.length - 1}, a "${kind}" event: ${reason}` : `replay failed: ${reason}`);
    process.exit(0);
  }
  const engine = (game as unknown as { engine: { send(c: Record<string, unknown>): Promise<Record<string, unknown>> } }).engine;
  // Twice: as the game stood at its last saved event, and after the first tick the server would make now
  // (the same moment for both builds: the wall time handed in, on the game's own clock).
  const last = game.lastNow;
  const now = Math.max(last, wall - game.epoch);
  const atLast = { engine: await engine.send({ cmd: "state", now: last }), page: await game.view(last) };
  const tick = await game.tick(now);
  const afterTick = { tick, engine: await engine.send({ cmd: "state", now }), page: await game.view(now) };
  writeFileSync(out, text({ failed: false, events: lines.length - 1, last, now, atLast, afterTick }));
  game.stop();
  console.log(`replayed ${lines.length - 1} events without a refusal`);
  process.exit(0);
}

/** The first place two values differ, as a path and the two values there. */
function differ(a: unknown, b: unknown, path: string): string | undefined {
  if (a === b) return undefined;
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return `${path}: ${a.length} entries against ${b.length}`;
    for (let i = 0; i < a.length; i++) {
      const d = differ(a[i], b[i], `${path}[${i}]`);
      if (d) return d;
    }
    return undefined;
  }
  if (a && b && typeof a === "object" && typeof b === "object" && !Array.isArray(a) && !Array.isArray(b)) {
    const x = a as Record<string, unknown>, y = b as Record<string, unknown>;
    for (const key of [...new Set([...Object.keys(x), ...Object.keys(y)])].sort()) {
      // A build with the floor under the shorts reports the units the house took over at the floor. A build
      // without it has no such number. Zero and absent are the same thing; anything else is a difference.
      if (key === "floored" && (x[key] ?? 0) === 0 && (y[key] ?? 0) === 0) continue;
      const d = differ(x[key], y[key], path ? `${path}.${key}` : key);
      if (d) return d;
    }
    return undefined;
  }
  return `${path}: ${text(a)} against ${text(b)}`;
}

function compare(fileA: string, fileB: string): void {
  const a = JSON.parse(readFileSync(fileA, "utf8")) as Record<string, unknown>;
  const b = JSON.parse(readFileSync(fileB, "utf8")) as Record<string, unknown>;
  if (a.failed || b.failed) {
    console.log(`different: ${a.failed ? "the first" : "the second"} binary did not replay the saved game${a.failed && b.failed ? ", and neither did the other" : ""}`);
    process.exit(1);
  }
  const d = differ(a, b, "");
  if (d) {
    console.log(`different: ${d}`);
    process.exit(1);
  }
  const page = (a.afterTick as { page: { season: unknown; markets: unknown[]; players: unknown } }).page;
  console.log(`same: ${a.events} events, season ${page.season}, ${page.markets.length} markets, ${page.players} players; compared at the last saved moment (${a.last}) and after a tick at ${a.now}`);
}

const [mode, ...args] = process.argv.slice(2);
if (mode === "replay" && args.length === 4) await replay(args[0]!, args[1]!, Number(args[2]), args[3]!);
else if (mode === "compare" && args.length === 2) compare(args[0]!, args[1]!);
else {
  console.error("usage: replay-state.ts replay <dataDir> <binary> <wallSeconds> <out.json> | compare <a.json> <b.json>");
  process.exit(2);
}
