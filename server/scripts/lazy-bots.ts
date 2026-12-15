// How much does a player earn with no skill at all? Each bot submits one test post, takes one position the
// moment the market opens, holds it for a fixed time, and cashes out. If a bot like this multiplies its
// money, the leaderboard only ranks who clicked first, and the rules need fixing.
// Usage: npm run bots        (from server/, after `lake build soon-engine`)
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { defaultBinary } from "../src/engine.ts";
import { Game, CLOCK_START } from "../src/game.ts";
import { fixtures } from "../src/fixtures.ts";

const USDC = 1e6;
const START = 10_250; // 10,000 plus the spotter bonus
const sizes = [0.25, 0.5, 1, 1.5]; // position notional as a multiple of the 10,000 put in
const holds = [1, 3, 6, 12]; // hours
const T0 = CLOCK_START;

async function run(post: string, side: 1 | -1, lev: number, hold: number): Promise<number | undefined> {
  const game = await Game.open(mkdtempSync(join(tmpdir(), "bot-")), process.env.SOON_ENGINE ?? defaultBinary());
  try {
    await game.signup("bot");
    // Times are counted from T0, where the server's own clock starts: see CLOCK_START.
    if (!(await game.submit(0, `test:${post}`, T0)).ok) return undefined;
    await game.fund(0, 0, 10_000 * USDC, T0 + 1);
    const heat = ((await game.view(T0 + 1, 0)) as any).markets[0].heat as number;
    const size = Math.floor((10_000 * USDC * lev * 1e6) / heat);
    if (!(await game.trade(0, 0, side * size, T0 + 2)).ok) return undefined; // refused: over the margin after price impact
    const end = Math.min(hold * 3600, 12 * 3600 - 1);
    for (let t = 1800; t <= end; t += 1800) await game.tick(T0 + t);
    const seat = ((await game.view(T0 + end + 1, 0)) as any).markets[0].seats[0];
    if (seat.pos !== 0) await game.trade(0, 0, -seat.pos, T0 + end + 1); // not already liquidated
    await game.cashOut(0, 0, T0 + end + 1);
    return Math.round((((await game.view(T0 + end + 2, 0)) as any).leaderboard[0].worth as number) / USDC);
  } finally {
    game.stop();
  }
}

let worst = 0;
for (const side of [1, -1] as const) {
  console.log(`\n${side > 0 ? "LONG" : "SHORT"} at the open. Best result over sizes ${sizes.join("x, ")}x; start ${START.toLocaleString("en-US")}.`);
  console.log("post".padEnd(13) + holds.map((h) => `hold ${h}h`.padStart(12)).join(""));
  for (const f of fixtures.filter((x) => x.verdict.qualifies)) {
    const row: string[] = [];
    for (const hold of holds) {
      const results = (await Promise.all(sizes.map((lev) => run(f.id, side, lev, hold)))).filter((r): r is number => r !== undefined);
      const best = results.length ? Math.max(...results) : START;
      worst = Math.max(worst, best);
      row.push(best.toLocaleString("en-US").padStart(12));
    }
    console.log(f.id.padEnd(13) + row.join(""));
  }
}
console.log(`\nBest any lazy bot did: ${worst.toLocaleString("en-US")} from ${START.toLocaleString("en-US")} (${(worst / START).toFixed(1)}x).`);
