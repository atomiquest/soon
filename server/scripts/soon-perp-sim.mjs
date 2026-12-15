// A numerical check of the SOON perp design (docs/soon-perp.md) before any Lean is written. Run: node server/scripts/soon-perp-sim.mjs
// price(net, t) = D(t) * (P0 + K*net), D(t) = 2^(-t/H); a ruling of "real" jumps to 100. Shorts post the whole jump as margin.
let seed = 12345; const rnd = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
const H = 24, K = 0.008, FEE = 0.005, FLOOR = 0.5;
const D = (t) => 2 ** (-t / H);
const level = (P0, net) => Math.max(0, P0 + K * net);
// cost of moving net from n to n+s at time t (integral of the curve), fee on notional
const cost = (P0, n, s, t) => { const a = D(t) * (P0 * s + K * ((n + s) ** 2 - n ** 2) / 2); return a + FEE * Math.abs(a); };

function world(P0, pReal, meanDays) { // one market: is it real, and when
  const real = rnd() < pReal; const tau = real ? -Math.log(1 - rnd()) * meanDays * 24 : Infinity;
  const dead = H * Math.log2(P0 / FLOOR); // hours until the open level fades to the floor
  return { real: real && tau < dead, tau, dead };
}
// 1. Lazy strategies against the house alone, 1 unit, many markets
function lazy(P0, pReal, meanDays, side, lev, n = 200000) {
  let pnl = 0, margin = 0, wins = 0;
  for (let i = 0; i < n; i++) {
    const w = world(P0, pReal, meanDays);
    const entry = cost(P0, 0, side, 0);            // signed cash paid (negative for a short: cash received)
    if (side > 0) {
      const m = entry / lev; margin += m;
      // liquidated when the price has fallen so that the loss reaches the margin (levered), else rides to the end
      const liqD = 1 - 1 / lev, tLiq = lev > 1 ? -H * Math.log2(Math.max(1e-9, 1 - (1 / lev) * 0.95)) : Infinity;
      let r;
      if (w.real && w.tau < tLiq) r = 100 - entry; else r = lev > 1 ? -m : -entry + (w.real ? 100 : 0);
      if (lev === 1 && !w.real) r = -entry;
      pnl += r; if (r > 0) wins++;
    } else {
      const got = -entry; margin += 100 - got;   // short: posts the whole jump
      const r = w.real ? got - 100 : got - FEE * 0; pnl += r; if (r > 0) wins++;
    }
  }
  return { ev_per_unit: +(pnl / n).toFixed(3), return_on_margin: +((pnl / margin) * 100).toFixed(1) + "%", win_rate: +((wins / n) * 100).toFixed(1) + "%" };
}
// Break-even opening level for holding one unit to the end: 100 x the chance the post is ruled real before it fades.
const fair = (P0, pReal, meanDays) => { let s = 0; const n = 400000; for (let i = 0; i < n; i++) s += world(P0, pReal, meanDays).real ? 100 : 0; return s / n; };
const pReal = 0.15, meanDays = 1.5;
console.log(`world: ${pReal * 100}% of posts turn out real, after ${meanDays} days on average; half-life ${H} h. Break-even opening level = ${fair(15, pReal, meanDays).toFixed(1)}`);
for (const P0 of [4, 7.5, 15, 30]) {
  console.log(`\nopen at ${P0}:`);
  console.log("  lazy long 1x  ", JSON.stringify(lazy(P0, pReal, meanDays, 1, 1)));
  console.log("  lazy long 3x  ", JSON.stringify(lazy(P0, pReal, meanDays, 1, 3)));
  console.log("  lazy short    ", JSON.stringify(lazy(P0, pReal, meanDays, -1, 1)));
}
// 2. Can a group of accounts milk the house with trades alone (no confirmation)? Random trade sequences, group ends flat.
let worst = -Infinity, tried = 0;
for (let i = 0; i < 200000; i++) {
  const P0 = 2 + rnd() * 40; let t = 0, net = 0, cash = 0; const steps = 2 + Math.floor(rnd() * 8);
  for (let j = 0; j < steps; j++) { const s = Math.round((rnd() - 0.5) * 2000); if (net + s < 0) continue; cash -= cost(P0, net, s, t); net += s; t += rnd() * 12; }
  cash -= cost(P0, net, -net, t); tried++; worst = Math.max(worst, cash);
}
console.log(`\ngroup round trips, never net short, no confirmation: ${tried} random sequences, best result for the group = ${worst.toFixed(4)} (must be <= 0)`);
// 3. What a hype wave looks like: 12 players pile in over 6 hours, then leave over the next day.
{ const P0 = 7.5; let net = 0; const rows = []; const buys = []; 
  for (let h = 0; h <= 48; h += 3) { if (h > 0 && h <= 6) for (let p = 0; p < 6; p++) { const s = 120; buys.push({ t: h - 3, paid: cost(P0, net, s, h - 3), s }); net += s; }
    if (h > 18 && buys.length) for (let p = 0; p < 3 && buys.length; p++) { const b = buys.shift(); b.got = -cost(P0, net, -b.s, h - 3); net -= b.s; rows.push(`${b.t}h buyer: paid ${b.paid.toFixed(0)}, got ${b.got.toFixed(0)}`); }
    process.stdout.write(`${h}h:${(D(h) * level(P0, net)).toFixed(1)} `); }
  console.log("\n " + rows.slice(0, 4).join("; ")); }

// 4. The same check for one account trading against a crowd that is already in: can it extract from the crowd's presence?
{ let worst = -Infinity; for (let i = 0; i < 200000; i++) { const P0 = 2 + rnd() * 40, crowd = Math.floor(rnd() * 3000); let t = rnd() * 20, net = crowd, cash = 0, mine = 0;
    for (let j = 0; j < 6; j++) { const s = Math.round((rnd() - 0.5) * 1500); if (mine + s < 0) continue; cash -= cost(P0, net, s, t); net += s; mine += s; t += rnd() * 6; }
    cash -= cost(P0, net, -mine, t); worst = Math.max(worst, cash); }
  console.log(`one long-only account beside a standing crowd: best result = ${worst.toFixed(4)} (must be <= 0)`); }
// 5. A short's whole life: opens at the fair level, never liquidated because the jump is fully posted.
{ const P0 = 15; const got = -cost(P0, 0, -1, 0); console.log(`short 1 unit at ${P0}: receives ${got.toFixed(2)}, posts ${(100 - got).toFixed(2)}; burger: keeps ${got.toFixed(2)} (${(got / (100 - got) * 100).toFixed(1)}% on what it posted); real: loses ${(100 - got).toFixed(2)}`); }
// 6. A 3x long: how long until decay alone liquidates it
console.log(`a 3x long is liquidated by decay alone after ${(-H * Math.log2(1 - 1 / 3)).toFixed(1)} h; a 2x long after ${(-H * Math.log2(0.5)).toFixed(1)} h; 1x is never liquidated`);
