// End to end against the real soon-engine binary: two players, a fake post that spikes, a liquidation,
// the leaderboard, a close, and a restart from the event log.
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { defaultBinary } from "../src/engine.ts";
import { Game } from "../src/game.ts";
import { serve } from "../src/http.ts";

const binary = process.env.SOON_ENGINE ?? defaultBinary();
const USDC = 1_000_000;

test("a game from sign-up to payout, with every number taken from the engine", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "soon-"));
  const game = await Game.open(dir, binary);
  let now = 0;
  const server = serve(game, () => now, "admin-key").listen(0);
  t.after(() => { server.close(); game.stop(); });
  const port = (server.address() as { port: number }).port;
  const call = async (method: string, path: string, body?: unknown, token?: string) => {
    const res = await fetch(`http://localhost:${port}${path}`, {
      method,
      headers: { "content-type": "application/json", ...(token ? { authorization: `Bearer ${token}` } : {}) },
      body: body === undefined ? undefined : JSON.stringify(body),
    });
    return { status: res.status, body: (await res.json()) as Record<string, any> };
  };

  // The web app is one static page, served with a content security policy.
  const page = await fetch(`http://localhost:${port}/`);
  assert.equal(page.status, 200);
  assert.match(page.headers.get("content-security-policy") ?? "", /default-src 'self'/);
  assert.match(await page.text(), /PLAY MONEY/);

  // Sign-up, and the rules around it.
  const ada = (await call("POST", "/api/signup", { name: "ada" })).body;
  const bob = (await call("POST", "/api/signup", { name: "bob" })).body;
  assert.equal(ada.player, 0);
  assert.equal(bob.player, 1);
  assert.equal((await call("POST", "/api/signup", { name: "ADA" })).status, 400, "duplicate name");
  assert.equal((await call("POST", "/api/trade", { market: 0, size: 1 })).status, 401, "no token");

  // The stand-in judge refuses a plain announcement; a vague post opens a market and pays the spotter.
  const refused = await call("POST", "/api/submit", { link: "test:announcement" }, ada.token);
  assert.equal(refused.status, 400);
  assert.match(refused.body.error, /not a rumor/);
  const opened = await call("POST", "/api/submit", { link: "test:spike" }, ada.token);
  assert.equal(opened.body.market, 0);
  assert.equal((await call("POST", "/api/submit", { link: "test:spike" }, bob.token)).status, 400, "one market per post");

  // Past the first hour (2x cap) so 5x is allowed. Bob shorts hard just before the spike; Ada goes long.
  now = 4500;
  await game.tick(now);
  assert.equal((await call("POST", "/api/fund", { market: 0, amount: 1000 * USDC }, bob.token)).status, 200);
  assert.equal((await call("POST", "/api/fund", { market: 0, amount: 1000 * USDC }, ada.token)).status, 200);
  assert.equal((await call("POST", "/api/fund", { market: 0, amount: 99_000 * USDC }, ada.token)).status, 400, "more than the wallet");
  const before = (await call("GET", "/api/state", undefined, bob.token)).body;
  const heat = before.markets[0].heat as number;
  const units = Math.floor((4 * 1000 * USDC * USDC) / heat); // about 4x of what each put in; a test choice, not a price
  assert.equal((await call("POST", "/api/trade", { market: 0, size: -units }, bob.token)).status, 200);
  assert.equal((await call("POST", "/api/trade", { market: 0, size: units }, ada.token)).status, 200);
  assert.equal((await call("POST", "/api/trade", { market: 0, size: units * 100 }, ada.token)).status, 400, "over the leverage cap");

  // The spike arrives; the timer's tick records it and liquidates Bob.
  now = 2 * 3600;
  const tick = (await game.tick(now)) as Record<string, any>;
  assert.deepEqual(tick.liquidated, [{ market: 0, players: [1] }]);
  const bobSees = (await call("GET", "/api/state", undefined, bob.token)).body;
  assert.match(bobSees.me.notices[0].text, /Liquidated in \$SOON-SPIKE/);
  assert.equal((await call("GET", "/api/state", undefined, ada.token)).body.me.notices.some((n: any) => /Liquidated/.test(n.text)), false, "notices are per player");

  // What the API shows is exactly what the engine says: no number is recomputed on the way.
  const shown = (await call("GET", "/api/state", undefined, ada.token)).body;
  const direct = await (game as any).engine.send({ cmd: "state", now });
  assert.equal(shown.markets[0].heat, direct.markets[0].heat);
  assert.equal(shown.markets[0].vault, direct.markets[0].vault);
  assert.equal(shown.markets[0].drift, 0);
  for (const [i, seat] of direct.markets[0].seats.entries()) {
    for (const key of ["capital", "pnl", "pos", "entry", "equity", "player"]) assert.equal(shown.markets[0].seats[i][key], seat[key], key);
  }
  assert.deepEqual(shown.leaderboard.map((r: any) => [r.player, r.worth]), direct.leaderboard.map((r: any) => [r.player, r.worth]));
  assert.equal(shown.me.wallet, direct.wallets[0]);
  assert.equal(shown.leaderboard[0].name, "ada", "the long is ahead after the spike");
  assert.equal(shown.markets[0].seats.find((s: any) => s.name === "bob").pos, 0, "bob was liquidated");
  assert.equal(shown.play_money, true);

  // A season cannot end while a market is open. After 12 hours the market closes and pays out.
  assert.equal((await call("POST", "/api/admin/reset", {}, "wrong")).status, 403);
  assert.equal((await call("POST", "/api/admin/reset", {}, "admin-key")).status, 400);
  now = 12 * 3600;
  const end = (await game.tick(now)) as Record<string, any>;
  assert.deepEqual(end.closed, [0]);
  const after = (await call("GET", "/api/state", undefined, ada.token)).body;
  assert.equal(after.markets[0].settled, true);
  assert.equal(after.markets[0].vault, 0);

  // Restart: a new process replaying the event log lands on exactly the same state.
  const again = await Game.open(dir, binary);
  t.after(() => again.stop());
  const replayed = await again.view(now, 0);
  assert.deepEqual(replayed.leaderboard, after.leaderboard);
  assert.deepEqual((replayed.markets as any[])[0].history, after.markets[0].history);
  assert.deepEqual(replayed.me, after.me);
  assert.match(after.me.notices[0].text, /\$SOON-SPIKE closed/);

  // An admin can take a market down while it is live; it settles at the heat of that moment, once.
  assert.equal((await call("POST", "/api/submit", { link: "test:slow-burn" }, bob.token)).body.market, 1);
  now += 3 * 3600;
  await game.tick(now);
  assert.equal((await call("POST", "/api/fund", { market: 1, amount: 500 * USDC }, bob.token)).status, 200);
  assert.equal((await call("POST", "/api/admin/remove", { market: 1 }, bob.token)).status, 403, "players cannot remove");
  const removed = await call("POST", "/api/admin/remove", { market: 1 }, "admin-key");
  assert.equal(removed.status, 200);
  assert.equal((await call("POST", "/api/admin/remove", { market: 1 }, "admin-key")).status, 400, "only once");
  const gone = (await call("GET", "/api/state", undefined, bob.token)).body;
  assert.equal(gone.markets[1].removed, true);
  assert.equal(gone.markets[1].open, false);
  assert.equal(gone.markets[1].vault, 0);
  assert.equal((await call("POST", "/api/trade", { market: 1, size: 1000 }, bob.token)).status, 400, "no trading a removed market");

  // Closing a position and cashing out puts everything, profit or loss included, back in the wallet at once.
  assert.equal((await call("POST", "/api/submit", { link: "test:second-wind" }, ada.token)).body.market, 2);
  now += 2 * 3600;
  await game.tick(now);
  assert.equal((await call("POST", "/api/fund", { market: 2, amount: 400 * USDC }, ada.token)).status, 200);
  const h2 = (await call("GET", "/api/state", undefined, ada.token)).body.markets[2].heat as number;
  const lot = Math.floor((400 * USDC * USDC) / h2);
  assert.equal((await call("POST", "/api/trade", { market: 2, size: lot }, ada.token)).status, 200);
  assert.equal((await call("POST", "/api/cashout", { market: 2 }, ada.token)).status, 400, "not with a position open");
  now += 1800;
  await game.tick(now);
  const shut = await call("POST", "/api/trade", { market: 2, size: -lot }, ada.token);
  assert.equal(shut.status, 200);
  const out = await call("POST", "/api/cashout", { market: 2 }, ada.token);
  assert.equal(out.status, 200);
  assert.equal(out.body.seat.capital, 0);
  assert.equal(out.body.seat.equity, 0);
  const cashed = (await call("GET", "/api/state", undefined, ada.token)).body;
  assert.equal(cashed.me.wallet, out.body.wallet);
  assert.equal(cashed.leaderboard.find((r: any) => r.name === "ada").worth, out.body.wallet, "nothing of ada's is left in any market");
  assert.equal((await call("POST", "/api/admin/remove", { market: 2 }, "admin-key")).status, 200);

  // New season: everyone back to 10,000.
  assert.equal((await call("POST", "/api/admin/reset", {}, "admin-key")).status, 200);
  const fresh = (await call("GET", "/api/state", undefined, bob.token)).body;
  assert.equal(fresh.season, 2);
  assert.equal(fresh.me.wallet, 10_000 * USDC);
  assert.equal(fresh.markets.length, 0);

});
