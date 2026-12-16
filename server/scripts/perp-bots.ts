// Lazy bots against the real soon-perp binary: does doing the same thing on every market make money?
// Each bot plays many markets alone against the house, 1,000 play USDC a market, in a made-up world where a
// fixed share of posts is ruled real after a random delay. Run: node scripts/perp-bots.ts   (from server/)
// The world is invented: this checks the engine for a built-in edge, not how real rumors behave.
// Then the mob: 20 accounts that each short every market at its opening with everything they have, alone and
// with a leveraged long of their own that is there to be liquidated.
// SOON_PERP_BIN=path runs another build of the binary (to compare before and after a rule change).
import { Engine } from "../src/engine.ts";
import { perpBinary } from "../src/perpgame.ts";

const binary = () => process.env.SOON_PERP_BIN ?? perpBinary();
let seed = 20261215;
const rnd = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
const U = 1_000_000, STAKE = 1000 * U, HOUR = 3600;
const P_REAL = 0.15, MEAN_DAYS = 1.5, MARKETS = Number(process.env.MARKETS ?? 400);

type Bot = { name: string; side: 1 | -1; lev: number };
const bots: Bot[] = [
  { name: "long 1x, hold", side: 1, lev: 1 },
  { name: "long 2x, hold", side: 1, lev: 2 },
  { name: "long 3x, hold", side: 1, lev: 3 },
  { name: "short, hold", side: -1, lev: 1 },
];

async function play(bot: Bot, opening: number): Promise<{ avg: number; wins: number; liquidated: number }> {
  let engine = new Engine(binary());
  const send = async (c: Record<string, unknown>) => engine.send(c as any);
  let now = 0, total = 0, wins = 0, liquidated = 0;
  await send({ cmd: "add_player" }); // player 0 is the spotter and never trades
  for (let k = 0; k < MARKETS; k++) {
    // The house mints a million per market, and the engine's totals must stay within what JSON numbers hold
    // exactly, so start a fresh engine every 400 markets. A real season never gets near that many.
    if (k > 0 && k % 400 === 0) {
      engine.stop();
      engine = new Engine(binary());
      now = 0;
      await send({ cmd: "add_player" });
    }
    const player = ((await send({ cmd: "add_player" })) as any).player as number;
    const market = ((await send({ cmd: "open_market", now, spotter: 0, opening: opening * U })) as any).market as number;
    const real = rnd() < P_REAL, realAt = now + Math.round(-Math.log(1 - rnd()) * MEAN_DAYS * 86400);
    // The largest size the engine accepts for this stake, found by asking it.
    const price = opening * U;
    let size = Math.floor(bot.side > 0 ? ((STAKE * bot.lev) / price) * U : (STAKE / (100 * U - price)) * U * 1.2);
    for (let i = 0; i < 40; i++) {
      const q = (await send({ cmd: "quote", market, now, size: bot.side * size, player, amount: STAKE })) as any;
      if (q.accepted) break;
      size = Math.floor(size * 0.95);
    }
    await send({ cmd: "fund", now, player, market, amount: STAKE });
    const t = (await send({ cmd: "trade", now, player, market, size: bot.side * size })) as any;
    if (!t.ok) throw new Error(`trade refused for ${bot.name}`);
    // Hold: tick every hour until the market is ruled real or fades.
    let wallet = 10000 * U - STAKE, done = false, wasLiquidated = false;
    while (!done) {
      now += HOUR;
      const ruled = real && now >= realAt ? ((await send({ cmd: "rule_real", market, now })) as any) : undefined;
      if (ruled?.ok) {
        wallet = ruled.wallets[player];
        done = true;
      } else {
        // Not real yet, or it faded in the very hour the news came: a faded market cannot be ruled any more.
        const r = (await send({ cmd: "tick", now })) as any;
        const row = r.markets.find((m: any) => m.market === market);
        if (row?.liquidated.includes(player)) wasLiquidated = true;
        if (!row || row.faded) {
          wallet = r.wallets[player];
          done = true;
        }
      }
    }
    // A liquidated seat still holds what was left: take it back.
    const out = (await send({ cmd: "state", now })) as any;
    const seat = out.markets[market].seats.find((s: any) => s.player === player);
    const result = wallet + (seat ? Math.max(0, Number(seat.equity)) : 0) - 10000 * U;
    total += result;
    if (result > 0) wins++;
    if (wasLiquidated) liquidated++;
  }
  engine.stop();
  return { avg: total / MARKETS / U, wins: wins / MARKETS, liquidated: liquidated / MARKETS };
}

const MOB = 20, WALLET = 10000 * U;

/** 20 fresh accounts short a new market one after another at its opening, each the most the engine takes
 * for its whole 10,000, and hold until the market is ruled real or fades. */
async function mob(opening: number, withLong: boolean): Promise<{ avg: number; ahead: number; traded: number; gone: number; hours: number; net: number; long: number; house: number }> {
  let engine = new Engine(binary());
  const send = async (c: Record<string, unknown>) => engine.send(c as any);
  let now = 0, total = 0, ahead = 0, traded = 0, gone = 0, hours = 0, net = 0, longTotal = 0;
  await send({ cmd: "add_player" });
  for (let k = 0; k < MARKETS; k++) {
    if (k > 0 && k % 100 === 0) {
      engine.stop();
      engine = new Engine(binary());
      now = 0;
      await send({ cmd: "add_player" });
    }
    const market = ((await send({ cmd: "open_market", now, spotter: 0, opening: opening * U })) as any).market as number;
    const real = rnd() < P_REAL, realAt = now + Math.round(-Math.log(1 - rnd()) * MEAN_DAYS * 86400);
    const players: number[] = [];
    // The mob's own long: up to 250 units at 3x on 2,000, opened first. It is there to be liquidated.
    let long = -1;
    if (withLong) {
      long = ((await send({ cmd: "add_player" })) as any).player as number;
      let lo = 0, hi = 250 * U;
      for (let i = 0; i < 24 && lo < hi; i++) {
        const mid = Math.ceil((lo + hi) / 2);
        const q = (await send({ cmd: "quote", market, now, size: mid, player: long, amount: 2000 * U })) as any;
        if (q.ok && q.accepted) lo = mid;
        else hi = mid - 1;
      }
      await send({ cmd: "fund", now, player: long, market, amount: 2000 * U });
      const t = (await send({ cmd: "trade", now, player: long, market, size: lo })) as any;
      if (!t.ok) throw new Error("the mob's long was refused after an accepted quote");
    }
    for (let j = 0; j < MOB; j++) {
      const player = ((await send({ cmd: "add_player" })) as any).player as number;
      players.push(player);
      // The largest short the engine accepts for the whole wallet, found by asking it.
      let lo = 0, hi = Math.floor((WALLET / (100 * U)) * U * 2);
      for (let i = 0; i < 24; i++) {
        const mid = Math.floor((lo + hi) / 2);
        const q = (await send({ cmd: "quote", market, now, size: -mid, player, amount: WALLET })) as any;
        if (q.ok && q.accepted) lo = mid;
        else hi = mid;
      }
      if (lo < 1000) continue; // under a thousandth of a unit: the engine takes no more shorts
      await send({ cmd: "fund", now, player, market, amount: WALLET });
      const t = (await send({ cmd: "trade", now, player, market, size: -lo })) as any;
      if (!t.ok) throw new Error("the mob's trade was refused after an accepted quote");
      traded++;
    }
    net += Number(((await send({ cmd: "state", now })) as any).markets[market].net) / U;
    const start = now;
    let wallets: number[] | undefined;
    while (!wallets) {
      now += HOUR;
      const ruled = real && now >= realAt ? ((await send({ cmd: "rule_real", market, now })) as any) : undefined;
      if (ruled?.ok) wallets = ruled.wallets;
      else {
        const r = (await send({ cmd: "tick", now })) as any;
        const row = r.markets.find((m: any) => m.market === market);
        if (!row || row.faded) {
          wallets = r.wallets;
          if (now - start <= 2 * HOUR) gone++;
        }
      }
    }
    hours += (now - start) / HOUR;
    for (const p of players) {
      const result = wallets[p] - WALLET;
      total += result;
      if (result > 0) ahead++;
    }
    if (long >= 0) longTotal += wallets[long] - WALLET;
  }
  engine.stop();
  const n = MARKETS * MOB;
  // What all the mob's accounts took out together is what the house paid: there is nobody else in the market.
  return { avg: total / n / U, ahead: ahead / n, traded: traded / n, gone: gone / MARKETS, hours: hours / MARKETS, net: net / MARKETS, long: longTotal / MARKETS / U, house: (total + longTotal) / MARKETS / U };
}

console.log(`${MARKETS} markets per row; ${P_REAL * 100}% are ruled real, ${MEAN_DAYS} days after opening on average; one-day half-life; 1,000 put in per market.`);
console.log("Average result per market, in play USDC (and as a share of the 1,000), with how often the bot came out ahead.\n");
for (const opening of [8, 15, 30]) {
  console.log(`markets open at ${opening}:`);
  for (const bot of bots) {
    seed = 20261215; // every bot sees the same sequence of worlds
    const r = await play(bot, opening);
    console.log(`  ${bot.name.padEnd(14)} ${r.avg >= 0 ? "+" : ""}${r.avg.toFixed(1).padStart(7)}  (${((r.avg / 1000) * 100).toFixed(1).padStart(6)}%)   ahead in ${(r.wins * 100).toFixed(0).padStart(3)}% of markets${bot.lev > 1 ? `, liquidated in ${(r.liquidated * 100).toFixed(0)}%` : ""}`);
  }
}

for (const withLong of [false, true]) {
  console.log(`\nThe mob: ${MOB} accounts short each market at its opening, one after another, each with its whole 10,000${withLong ? ", after one more account of theirs opened a 3x long of up to 250 units on 2,000" : ""}.`);
  console.log("Average result per shorting account per market in play USDC, what the house pays the whole mob per market, the net position they reach, how often the market is gone within two hours, and how long a market lasts.\n");
  for (const opening of [8, 15, 30]) {
    seed = 20261215;
    const r = await mob(opening, withLong);
    console.log(`  open at ${String(opening).padStart(2)}: ${r.avg >= 0 ? "+" : ""}${r.avg.toFixed(1).padStart(7)} per short account${withLong ? `, the long ${r.long >= 0 ? "+" : ""}${r.long.toFixed(1)}` : ""}; the house pays ${r.house.toFixed(0)} a market; ahead in ${(r.ahead * 100).toFixed(0)}% of account-markets; ${(r.traded * 100).toFixed(0)}% of the accounts got a short in; net ${r.net.toFixed(0)} units; gone within two hours in ${(r.gone * 100).toFixed(0)}% of markets; a market lasts ${r.hours.toFixed(1)} hours on average`);
  }
}
