// The SOON index game through the real soon-perp binary: listing, trading, the bleed, a ruling, fading, replay.
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, writeFileSync, readdirSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { PerpGame, perpBinary, postTime, HOUSE_NAME } from "../src/perpgame.ts";

const binary = perpBinary();
const U = 1_000_000;
// Post ids carry their time. These are a few minutes old on the tests' wall clock.
const wall = 1_800_000_000;
const idAt = (secondsAgo: number, n = 0) => String(((BigInt(wall - secondsAgo) * 1000n - 1288834974657n) << 22n) + BigInt(n));
const link = (secondsAgo: number, n = 0, handle = "BigAccount") => `https://x.com/${handle}/status/${idAt(secondsAgo, n)}`;
const terms = { realIf: "Real if the product ships this week.", half: 86400 };
const open = (dir = mkdtempSync(join(tmpdir(), "soon-")), extra = {}) => PerpGame.open(dir, binary, { wallClock: () => wall, ...extra });
const model = async (_s: string, user: string) => {
  const t = (JSON.parse(user).post_text as string).toLowerCase();
  const vague = t.includes("soon");
  return JSON.stringify({ qualifies: vague, vagueness: vague ? 80 : 5, off_limits: t.includes("ill") ? ["health"] : [], reason: vague ? "a tease" : "plain" });
};

test("a post id made for a time gives that time back", () => {
  assert.equal(postTime(idAt(600)), wall - 600);
});

test("a whole market: listed, traded, bled, liquidated, ruled real; then replayed", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "soon-"));
  const game = await open(dir);
  t.after(() => game.stop());
  const ada = ((await game.signup("ada")) as any).player as number;
  const bob = ((await game.signup("bob")) as any).player as number;
  const cy = ((await game.signup("cy")) as any).player as number;

  // The moderator lists a post. It opens at 15 with no record yet, and the house is the spotter.
  assert.equal(game.openingLevel(), 15 * U);
  const listed = (await game.addByModerator({ link: link(600), text: "something is coming soon", ...terms }, 0)) as any;
  assert.deepEqual([listed.ok, listed.market, listed.price], [true, 0, 15 * U]);
  let v = (await game.view(0, ada)) as any;
  assert.deepEqual([v.markets[0].ticker, v.markets[0].spotter, v.markets[0].real_if, v.markets[0].outcome], ["BIGACCOUNT", HOUSE_NAME, terms.realIf, "live"]);
  assert.equal(v.markets[0].link, `https://x.com/BigAccount/status/${idAt(600)}`);
  assert.deepEqual(v.leaderboard.map((r: any) => r.name), ["ada", "bob", "cy"], "the house is not ranked");

  // A quote changes nothing; the trade then costs exactly what was quoted.
  const q = (await game.quote(0, 50 * U, 0)) as any;
  assert.deepEqual([q.cost, q.fee, q.paid, q.price_after], [760 * U, 3_800_000, 763_800_000, 15_400_000]);
  assert.match((await game.trade(ada, 0, 50 * U, 0) as any).error, /engine refused/, "no money at the table yet");
  assert.equal((await game.fund(ada, 0, 1000 * U, 0)).ok, true);
  const bought = (await game.trade(ada, 0, 50 * U, 0)) as any;
  assert.deepEqual([bought.paid, bought.price], [763_800_000, 15_400_000]);

  // A short has to cover the whole jump to 100.
  assert.equal((await game.fund(bob, 0, 5000 * U, 60)).ok, true);
  assert.match((await game.trade(bob, 0, -100 * U, 60) as any).error, /engine refused/);
  const short = (await game.trade(bob, 0, -40 * U, 60)) as any;
  assert.equal(short.paid, -606_341_525);
  assert.equal(short.seat.equity_at_100, 1_606_341_525);

  // A long near 3x: 53 units on 300. 55 units is refused: a long's margin is measured after its exit gap
  // (what selling the whole position would lose against the mark), and 55 units no longer clears a third.
  assert.equal((await game.fund(cy, 0, 300 * U, 120)).ok, true);
  assert.match((await game.trade(cy, 0, 80 * U, 120) as any).error, /engine refused/);
  assert.match((await game.trade(cy, 0, 55 * U, 120) as any).error, /engine refused/);
  assert.equal(((await game.trade(cy, 0, 53 * U, 120)) as any).paid, 813_963_098);

  // Half a day of bleed liquidates the 3x long. Nothing else did it.
  const quietTick = (await game.tick(3600)) as any;
  assert.equal(quietTick.quiet, true);
  const tick = (await game.tick(43200)) as any;
  assert.deepEqual(tick.markets[0].liquidated, [cy]);
  v = (await game.view(43200, cy)) as any;
  assert.match(v.me.notices[0].text, /Liquidated in BIGACCOUNT-USDC/);
  assert.equal(v.markets[0].seat.pos, 0);
  assert.ok(v.markets[0].price < 12 * U && v.markets[0].history.length >= 5);

  // The ruling needs a link, settles at 100, pays the long, costs the short, and cannot be repeated.
  assert.match((await game.rule(0, "trust me", 70000) as any).error, /Give a link/);
  const ruled = (await game.rule(0, "https://example.com/announcement", 70000)) as any;
  assert.deepEqual([ruled.ok, ruled.settled_at], [true, 100 * U]);
  assert.match((await game.rule(0, "https://example.com/again", 70001) as any).error, /not live/);
  assert.match((await game.trade(ada, 0, U, 70002) as any).error, /not live/);
  v = (await game.view(70002, ada)) as any;
  assert.deepEqual([v.markets[0].outcome, v.markets[0].settled_at, v.markets[0].evidence], ["real", 100 * U, "https://example.com/announcement"]);
  assert.equal(v.me.wallet, 9000 * U + 1000 * U - 763_800_000 + 50 * 100 * U, "the long is paid 100 a unit");
  const bobView = (await game.view(70002, bob)) as any;
  assert.equal(bobView.me.wallet, 5000 * U + 1_606_341_525);
  assert.match(bobView.me.notices[0].text, /ruled REAL/);
  assert.deepEqual(v.record, { real: 1, faded: 0 });
  assert.equal(game.openingLevel(), 23 * U, "one of one turned out real: (1 + 1.5) / (1 + 10) = 23%");

  // A restart replays to the same game.
  const again = await open(dir);
  t.after(() => again.stop());
  assert.deepEqual(await again.view(70002, ada), v);
  assert.equal(again.openingLevel(), 23 * U);
});

test("a market nobody feeds fades and settles at its mark; the season ends by itself", async (t) => {
  const game = await open(undefined, { halfLives: [3600, 86400] });
  t.after(() => game.stop());
  const ada = ((await game.signup("ada")) as any).player as number;
  assert.equal((await game.addByModerator({ link: link(60), realIf: terms.realIf, half: 3600, opening: 8 }, 100000)).ok, true);
  assert.equal((await game.fund(ada, 0, 2000 * U, 100000)).ok, true);
  assert.equal(((await game.trade(ada, 0, 100 * U, 100000)) as any).paid, 844_200_000);
  assert.equal(((await game.tick(103600)) as any).markets[0].faded, false);
  const faded = (await game.tick(116000)) as any;
  assert.equal(faded.markets[0].faded, true);
  const v = (await game.view(116000, ada)) as any;
  assert.deepEqual([v.markets[0].outcome, v.markets[0].settled_at], ["faded", 427_785]);
  assert.equal(v.me.wallet, 10000 * U - 844_200_000 + 42_778_500, "100 units paid out at the mark, 0.427785");
  assert.deepEqual(v.record, { real: 0, faded: 1 });
  assert.equal(game.openingLevel(), 14 * U, "one of one faded: 1.5 / 11 = 14%");

  const end = (await game.tick(8 * 86400)) as any;
  assert.equal(end.season_ended, 1);
  const next = (await game.view(8 * 86400, ada)) as any;
  assert.deepEqual([next.season, next.markets.length, next.me.wallet, next.last_season.podium[0].name], [2, 0, 10000 * U, "ada"]);
  assert.deepEqual(next.record, { real: 0, faded: 1 }, "the record carries over seasons");
});

test("players send posts to the moderator, who sets the terms; every refusal", async (t) => {
  const game = await open(undefined, { judgeModel: model });
  t.after(() => game.stop());
  const ada = ((await game.signup("ada")) as any).player as number;
  const bob = ((await game.signup("bob")) as any).player as number;
  const send = (p: number, l: string, now: number, over = {}) => game.submit(p, { link: l, text: "big things soon", bigAccount: true, ...over }, now);

  for (const bad of ["https://x.com.evil.io/a/status/" + idAt(60), "http://x.com/a/status/" + idAt(60), "https://x.com/a", "javascript:alert(1)"]) {
    const p = ((await game.signup("p" + Math.random().toString(36).slice(2, 8))) as any).player as number;
    assert.match((await send(p, bad, 0) as any).error, /link to a post on X/, bad);
  }
  assert.match((await send(ada, link(60), 10, { bigAccount: false }) as any).error, /big public accounts/);
  assert.match((await send(ada, link(8 * 86400), 20) as any).error, /more than a week old \(posted 8 days ago\)/);
  assert.match((await send(ada, link(-3600), 30) as any).error, /not point to a real post/);
  assert.match((await send(ada, link(60), 35) as any).error, /You can send 3 posts an hour/);
  assert.match((await send(bob, link(60, 1), 40, { text: "he is ill, more soon" }) as any).error, /Off limits: health/);
  assert.deepEqual(await send(bob, link(60, 2), 50), { ok: true, pending: true });
  assert.equal((await game.view(50, bob) as any).markets.length, 0, "nothing opens before the moderator decides");
  const cy = ((await game.signup("cy")) as any).player as number;
  assert.match((await send(cy, link(60, 2), 60) as any).error, /already waiting/);
  assert.deepEqual(await send(cy, link(90, 3), 70, { text: "we shipped v2 today" }), { ok: true, pending: true });

  const q = (game.queue(120) as any).queue;
  assert.deepEqual(q.map((r: any) => [r.by, r.advice.qualifies, r.advice.vagueness, r.sent_minutes_ago]), [["bob", true, 80, 1], ["cy", false, 5, 0]]);
  assert.match((await game.approve(q[0].id, { realIf: "soon", half: 86400 }, 130) as any).error, /what will count as real/);
  assert.match((await game.approve(q[0].id, { ...terms, half: 5 }, 130) as any).error, /half-life/);
  assert.match((await game.approve(q[0].id, { ...terms, opening: 99 }, 130) as any).error, /1 to 60/);
  const ok = (await game.approve(q[0].id, { ...terms, half: 259200, opening: 30 }, 140)) as any;
  assert.deepEqual([ok.ok, ok.price], [true, 30 * U]);
  let v = (await game.view(140, bob)) as any;
  assert.deepEqual([v.markets[0].spotter, v.markets[0].half, v.markets[0].vagueness, v.me.wallet], ["bob", 259200, 80, 10250 * U]);
  assert.match(v.me.notices[0].text, /Your post is listed/);
  assert.match((await game.approve(q[0].id, terms, 150) as any).error, /not waiting/);
  assert.match((await game.addByModerator({ link: link(60, 2), ...terms }, 150) as any).error, /already has a market/);
  assert.match((await game.addByModerator({ link: link(90, 3), ...terms }, 150) as any).error, /Approve it in the queue/);
  assert.equal((await game.reject(q[1].id, 160)).ok, true);
  assert.match(((await game.view(160, cy)) as any).me.notices[0].text, /did not list/);

  // Blocking is by handle; removal pays everyone at the mark.
  assert.equal((await game.block("@BigAccount")).ok, true);
  assert.match((await game.addByModerator({ link: link(60, 9), ...terms }, 170) as any).error, /cannot be listed/);
  assert.equal((await game.fund(ada, 0, 500 * U, 180)).ok, true);
  assert.equal((await game.trade(ada, 0, 10 * U, 180)).ok, true);
  assert.equal((await game.remove(0, 200)).ok, true);
  v = (await game.view(200, ada)) as any;
  assert.equal(v.markets[0].outcome, "removed");
  assert.ok(v.me.wallet > 9990 * U && v.me.wallet < 10000 * U, "back in the wallet, less the fee and spread");
  assert.deepEqual(v.record, { real: 0, faded: 0 }, "a removed market does not count toward the record");
});

test("a saved heat game is set aside, not replayed", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "soon-"));
  writeFileSync(join(dir, "events.jsonl"), JSON.stringify({ t: "rules", v: 2, epoch: 1 }) + "\n" + JSON.stringify({ t: "signup", name: "old", token: "x" }) + "\n");
  const game = await open(dir);
  t.after(() => game.stop());
  assert.equal(((await game.view(0)) as any).leaderboard.length, 0);
  assert.ok(readdirSync(dir).some((f) => f.startsWith("events.before-rules-100.")));
});

test("players call a post real with a bond; an undisputed call stands, a disputed one goes to the moderator", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "soon-"));
  const game = await open(dir);
  t.after(() => game.stop());
  const [ada, bob, cy] = await Promise.all(["ada", "bob", "cy"].map(async (n) => ((await game.signup(n)) as any).player as number));
  const ev = "https://example.com/announcement";
  assert.equal((await game.addByModerator({ link: link(600), ...terms }, 0)).ok, true);
  assert.equal((await game.fund(ada, 0, 1000 * U, 0)).ok, true);
  assert.equal((await game.trade(ada, 0, 50 * U, 0)).ok, true);
  assert.equal((await game.fund(bob, 0, 5000 * U, 60)).ok, true);
  assert.equal((await game.trade(bob, 0, -40 * U, 60)).ok, true);

  // Cy calls it real: 500 leaves the wallet. Bob, who is short, hears about it and disputes with his own 500.
  assert.match((await game.call(cy, 0, "it just is", 1000) as any).error, /Give a link/);
  const called = (await game.call(cy, 0, ev, 1000)) as any;
  assert.deepEqual([called.ok, called.wallet, called.expires_at], [true, 9500 * U, 1000 + 6 * 3600]);
  assert.match((await game.call(ada, 0, ev, 1001) as any).error, /already called/);
  assert.match((await game.dispute(cy, 0, undefined, 1002) as any).error, /your own call/);
  assert.match(((await game.view(1002, bob)) as any).me.notices[0].text, /cy called BIGACCOUNT-USDC real/);
  let v = (await game.view(1002, bob)) as any;
  assert.deepEqual([v.markets[0].call.by, v.markets[0].call.evidence, v.markets[0].call.disputed_by, v.markets[0].call.expires_at, v.bond, v.finder], ["cy", ev, null, 22600, 500 * U, 250 * U]);
  assert.equal(((await game.dispute(bob, 0, "https://example.com/denial", 2000)) as any).wallet, 4500 * U);
  assert.match((await game.dispute(ada, 0, undefined, 2001) as any).error, /already disputed/);
  assert.deepEqual((game.queue(2001) as any).calls, [{ market: 0, ticker: "BIGACCOUNT", real_if: terms.realIf, by: "cy", evidence: ev, disputed_by: "bob", counter: "https://example.com/denial" }]);

  // The window passes: a disputed call does not stand by itself. The moderator finds it wrong.
  assert.equal(((await game.tick(30000)) as any).markets[0].upheld, false);
  assert.equal((await game.notReal(0, 30100)).ok, true);
  assert.match((await game.notReal(0, 30101) as any).error, /no open call/);
  assert.equal(((await game.view(30101, bob)) as any).me.wallet, 5500 * U, "the disputer gets both bonds");
  assert.equal(((await game.view(30101, cy)) as any).me.wallet, 9500 * U, "the caller's bond is gone");
  assert.equal(((await game.view(30101, cy)) as any).markets[0].open, true, "the market carries on");

  // Ada calls it. Nobody disputes. Six hours later it stands.
  assert.equal((await game.call(ada, 0, ev, 40000)).ok, true);
  assert.equal(((await game.tick(61599)) as any).markets[0].upheld, false);
  assert.match((await game.dispute(bob, 0, undefined, 61600) as any).error, /window has closed/);
  const stood = (await game.tick(61600)) as any;
  assert.deepEqual([stood.markets[0].upheld, stood.quiet], [true, false]);
  v = (await game.view(61600, ada)) as any;
  assert.deepEqual([v.markets[0].outcome, v.markets[0].settled_at, v.markets[0].evidence, v.markets[0].call], ["real", 100 * U, ev, null]);
  assert.equal(v.me.wallet, 14_486_200_000, "the bond back, the finder's 250, and 50 units at 100");
  assert.match(v.me.notices[0].text, /Your call on BIGACCOUNT-USDC stood/);
  assert.equal(((await game.view(61600, bob)) as any).me.wallet, 7_106_341_525);
  assert.deepEqual(v.record, { real: 1, faded: 0 });
  assert.match((await game.call(cy, 0, ev, 61700) as any).error, /not live/);

  // The moderator rules a called market real: the call stands at once. A removed market returns the bond.
  assert.equal((await game.addByModerator({ link: link(500, 1), ...terms }, 70000)).ok, true);
  assert.equal((await game.call(cy, 1, ev, 70010)).ok, true);
  assert.equal((await game.rule(1, ev, 70020)).ok, true);
  assert.equal(((await game.view(70020, cy)) as any).me.wallet, 9750 * U);
  assert.equal((await game.addByModerator({ link: link(400, 2), ...terms }, 80000)).ok, true);
  assert.equal((await game.call(cy, 2, ev, 80010)).ok, true);
  assert.equal((await game.remove(2, 80020)).ok, true);
  v = (await game.view(80020, cy)) as any;
  assert.equal(v.me.wallet, 9750 * U);
  assert.match(v.me.notices[0].text, /Your bond is back/);

  const again = await open(dir);
  t.after(() => again.stop());
  assert.deepEqual(await again.view(80020, cy), v);
});

test("the moderator gives a player a new sign-in; the old one stops working, and a restart keeps it", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "soon-"));
  const game = await open(dir);
  t.after(() => game.stop());
  const first = (await game.signup("ada")) as any;
  assert.match((await game.rekey("nobody") as any).error, /No player has that name/);
  const again = (await game.rekey(" ADA ")) as any;
  assert.equal(again.ok, true);
  assert.notEqual(again.token, first.token);
  assert.equal(game.playerOf(first.token), undefined);
  assert.equal(game.playerOf(again.token), first.player);
  const reopened = await open(dir);
  t.after(() => reopened.stop());
  assert.equal(reopened.playerOf(again.token), first.player);
  assert.equal(reopened.playerOf(first.token), undefined);
});

test("the moderator may list a post up to 30 days old; players only up to a week", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  const terms = { realIf: "the thing it hints at is announced", half: 86400 };
  assert.match((await game.addByModerator({ link: link(31 * 86400, 7), ...terms }, 30) as any).error, /more than 30 days old/);
  const old12 = (await game.addByModerator({ link: link(12 * 86400, 8), ...terms }, 30)) as any;
  assert.equal(old12.ok, true, old12.error);
});

test("a season ends on time: markets still live are closed at their mark, everyone is paid, and it resets", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  const ada = ((await game.signup("ada")) as any).player as number;
  const bob = ((await game.signup("bob")) as any).player as number;
  const terms = { realIf: "the thing it hints at is announced", half: 604800 };
  assert.equal((await game.addByModerator({ link: link(600), ...terms }, 0)).ok, true);
  assert.equal((await game.fund(ada, 0, 1000 * U, 0)).ok, true);
  assert.equal((await game.trade(ada, 0, 50 * U, 0)).ok, true);
  assert.equal((await game.fund(bob, 0, 5000 * U, 60)).ok, true);
  assert.equal((await game.trade(bob, 0, -40 * U, 60)).ok, true);
  // One tick short of a week: nothing ends.
  const before = (await game.tick(7 * 86400 - 300)) as any;
  assert.equal(before.season_ended, undefined);
  let v = (await game.view(7 * 86400 - 300, ada)) as any;
  assert.deepEqual([v.season, v.markets[0].outcome], [1, "live"]);
  const worth = Object.fromEntries(v.leaderboard.map((r: any) => [r.name, Number(r.worth)]));
  // The week is up: the market is still live (a 7-day half-life), and the season ends anyway.
  const end = (await game.tick(7 * 86400)) as any;
  assert.equal(end.season_ended, 1);
  v = (await game.view(7 * 86400, ada)) as any;
  assert.deepEqual([v.season, v.markets.length, v.me.wallet], [2, 0, 10000 * U]);
  // The podium is what everyone was worth when it closed: the long lost a little to the bleed, the short gained.
  const podium = Object.fromEntries(v.last_season.podium.map((r: any) => [r.name, Number(r.worth)]));
  assert.ok(podium.bob > 10000 * U && podium.ada < 10000 * U, JSON.stringify(podium));
  assert.ok(Math.abs(podium.ada - worth.ada) < 2 * U && Math.abs(podium.bob - worth.bob) < 2 * U, "closed at the mark, close to the worth just before");
  assert.deepEqual(v.record, { real: 0, faded: 0 }, "a market closed by the season is neither real nor a nothing burger");
});

test("a post that turned out real is not listed again, in this season or the next", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  await game.signup("ada");
  const terms = { realIf: "the thing it hints at is announced", half: 86400 };
  const l = link(600);
  assert.equal((await game.addByModerator({ link: l, ...terms }, 0)).ok, true);
  assert.equal((await game.rule(0, "https://example.com/proof", 100)).ok, true);
  assert.match((await game.addByModerator({ link: l, ...terms }, 200) as any).error, /already turned out real/);
  assert.equal(((await game.tick(7 * 86400)) as any).season_ended, 1);
  assert.match((await game.addByModerator({ link: l, ...terms }, 7 * 86400 + 60) as any).error, /already turned out real/);
});

test("the page gets the top of the players table, plus the reader's own row when it is further down", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  for (let i = 0; i < 103; i++) await game.signup(`p${i}`);
  assert.equal((await game.addByModerator({ link: link(600), realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  // The last to sign up pays a fee, so ends below everyone else.
  assert.equal((await game.fund(102, 0, 1000 * 1_000_000, 10)).ok, true);
  assert.equal((await game.trade(102, 0, 5_000_000, 20)).ok, true);
  const anyone = (await game.view(30)) as any, last = (await game.view(30, 102)) as any;
  assert.equal(anyone.players, 103);
  assert.equal(anyone.leaderboard.length, 100);
  assert.equal(last.leaderboard.length, 101);
  assert.deepEqual([last.leaderboard[100].name, last.leaderboard[100].rank], ["p102", 103]);
  assert.equal(last.markets[0].seat.player, 102);
});

test("a market has its own address: the page with that market's preview, and a card picture", async (t) => {
  const { serve } = await import("../src/perphttp.ts");
  const { readPng } = await import("../src/card.ts");
  const game = await open();
  const server = serve(game, () => 100, "k").listen(0);
  t.after(() => { server.close(); game.stop(); });
  await new Promise((r) => server.once("listening", r));
  const base = `http://localhost:${(server.address() as any).port}`;
  assert.equal((await game.addByModerator({ link: link(600), realIf: 'The thing it hints at is announced. "Soon" does not count <ever>.', half: 86400, text: "something is coming 👀" }, 0)).ok, true);
  const ticker = ((await game.view(10)) as any).markets[0].ticker;

  const page = await (await fetch(`${base}/m/${ticker}`)).text();
  assert.match(page, new RegExp(`<meta property="og:image" content="${base}/m/${ticker}\\.png">`));
  assert.match(page, new RegExp(`<meta property="og:title" content="${ticker}-USDC: real, or a nothing burger\\?">`));
  assert.match(page, /og:description" content="“something is coming 👀” Real if: The thing it hints at is announced\. &quot;Soon&quot; does not count &lt;ever&gt;\./);
  // Lower case works too, and the plain page is unchanged.
  assert.match(await (await fetch(`${base}/m/${ticker.toLowerCase()}`)).text(), new RegExp(`/m/${ticker}\\.png`));
  assert.match(await (await fetch(`${base}/`)).text(), /og:image" content="[^"]*\/card\.jpg/);

  const card = await fetch(`${base}/m/${ticker}.png`);
  assert.equal(card.headers.get("content-type"), "image/png");
  const picture = readPng(Buffer.from(await card.arrayBuffer()));
  assert.deepEqual([picture.width, picture.height, picture.channels], [1200, 630, 3]);

  // A ticker nobody has: the ordinary page, and no picture.
  assert.match(await (await fetch(`${base}/m/NOBODY`)).text(), /og:image" content="[^"]*\/card\.jpg/);
  assert.equal((await fetch(`${base}/m/NOBODY.png`)).status, 404);
});

test("the ball's answer about a market has its own address, preview and card", async (t) => {
  const { serve, ballAnswers } = await import("../src/perphttp.ts");
  const { readPng } = await import("../src/card.ts");
  const game = await open();
  const server = serve(game, () => 100, "k").listen(0);
  t.after(() => { server.close(); game.stop(); });
  await new Promise((r) => server.once("listening", r));
  const base = `http://localhost:${(server.address() as any).port}`;
  assert.equal((await game.addByModerator({ link: link(601), realIf: "The thing it hints at is announced.", half: 86400, text: "something is coming" }, 0)).ok, true);
  const ticker = ((await game.view(10)) as any).markets[0].ticker;
  // The answers come from the page's own list.
  const all = ballAnswers();
  assert.ok(all.length >= 20);
  const huge = all.findIndex((a) => a[1] === "HUGE IF TRUE."), eyes = all.findIndex((a) => !/[A-Z]/.test(a[1]));
  assert.ok(huge >= 0 && eyes >= 0);

  const page = await (await fetch(`${base}/m/${ticker}/ball/${huge}`)).text();
  assert.match(page, new RegExp(`<meta property="og:image" content="${base}/m/${ticker}/ball/${huge}\\.png">`));
  assert.match(page, new RegExp(`<meta property="og:url" content="${base}/m/${ticker}/ball/${huge}">`));
  assert.match(page, new RegExp(`<meta property="og:title" content="I asked the ball about ${ticker}-USDC\\. “HUGE IF TRUE\\.”">`));
  assert.match(await (await fetch(`${base}/m/${ticker}/ball/${eyes}`)).text(), /It just looked at me\./);
  // Every answer draws a card of the right size, the wordless one included.
  for (let k = 0; k < all.length; k++) {
    const card = await fetch(`${base}/m/${ticker.toLowerCase()}/ball/${k}.png`);
    assert.equal(card.headers.get("content-type"), "image/png");
    const picture = readPng(Buffer.from(await card.arrayBuffer()));
    assert.deepEqual([picture.width, picture.height], [1200, 630]);
  }
  // An answer that does not exist: the market's ordinary preview, and no picture. A market that does not exist: no picture.
  assert.match(await (await fetch(`${base}/m/${ticker}/ball/999`)).text(), new RegExp(`og:image" content="${base}/m/${ticker}\\.png"`));
  assert.equal((await fetch(`${base}/m/${ticker}/ball/999.png`)).status, 404);
  assert.equal((await fetch(`${base}/m/NOBODY/ball/0.png`)).status, 404);
  // The market's own card still works.
  assert.equal((await fetch(`${base}/m/${ticker}.png`)).headers.get("content-type"), "image/png");
});

test("card text: letters the sheet lacks are dropped, long text ends with an ellipsis", async () => {
  const { wrap, marketCard, readPng } = await import("../src/card.ts");
  const { readFileSync } = await import("node:fs");
  const faces = JSON.parse(readFileSync(new URL("../public/card-glyphs.json", import.meta.url), "utf8"));
  const lines = wrap(faces.rule, "one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen", 300, 2);
  assert.equal(lines.length, 2);
  assert.equal(lines[1].endsWith("…"), true);
  const picture = readPng(marketCard({ ticker: "陶冶-2", handle: "x", text: "只有中文 👀", realIf: "ok" }));
  assert.equal(picture.width, 1200);
});

test("names that read as the game itself are refused, and the moderator can rename a player", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  for (const taken of ["SOON", "s0on", "s o o n", "Moderator", "admin", "the.house", "tradesoon"]) assert.match(((await game.signup(taken)) as any).error ?? "", /kept for the game/, taken);
  assert.equal((await game.signup("sooner")).ok, true);
  const bad = await game.signup("rude name");
  assert.equal(bad.ok, true);
  await game.signup("ada");
  assert.match(((await game.rename("nobody", "x")) as any).error, /No player/);
  assert.match(((await game.rename("rude name", "ada")) as any).error, /taken/);
  assert.equal(((await game.rename("rude name", "")) as any).name, "player 1");
  const v = (await game.view(10, 1)) as any;
  assert.equal(v.leaderboard.some((r: any) => r.name === "rude name"), false);
  assert.equal(v.me.name, "player 1");
  assert.match(v.me.notices[0].text, /changed your name to player 1/);
  // The same sign-in still works, and the name is free again.
  assert.equal(game.playerOf((bad as any).token), 1);
  assert.equal((await game.signup("rude name")).ok, true);
});

test("a finished season has its own address, preview and results card", async (t) => {
  const { serve } = await import("../src/perphttp.ts");
  const { readPng } = await import("../src/card.ts");
  const game = await open();
  let now = 0;
  const server = serve(game, () => now, "k").listen(0);
  t.after(() => { server.close(); game.stop(); });
  await new Promise((r) => server.once("listening", r));
  const base = `http://localhost:${(server.address() as any).port}`;
  await game.signup("ada");
  await game.signup("bob");
  assert.equal((await game.addByModerator({ link: link(600), realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  assert.equal((await game.fund(0, 0, 1000 * 1_000_000, 10)).ok, true);
  assert.equal((await game.trade(0, 0, 5_000_000, 20)).ok, true);
  // Not over yet: no card, and the address shows the ordinary page.
  assert.equal((await fetch(`${base}/s/1.png`)).status, 404);
  assert.match(await (await fetch(`${base}/s/1`)).text(), /og:image" content="[^"]*\/card\.jpg/);

  now = 7 * 86400;
  assert.equal(((await game.tick(now)) as any).season_ended, 1);
  const last = ((await game.view(now)) as any).last_season;
  assert.deepEqual([last.season, last.players, last.rumors, last.real, last.burgers, last.podium.length], [1, 2, 1, 0, 1, 2]); // a 1-day half-life: it starved long before the week was up
  assert.equal(last.podium[0].name, "bob", "bob never traded, so he kept his 10,000; ada paid a fee and bled");

  const page = await (await fetch(`${base}/s/1`)).text();
  assert.match(page, /<meta property="og:title" content="Season 1 of S👀N: bob won">/);
  assert.match(page, new RegExp(`<meta property="og:image" content="${base}/s/1\\.png">`));
  assert.match(page, /og:description" content="1\. bob 10,000  2\. ada [\d,]+\. 1 rumors, 0 came true\./);
  const picture = readPng(Buffer.from(await (await fetch(`${base}/s/1.png`)).arrayBuffer()));
  assert.deepEqual([picture.width, picture.height], [1200, 630]);
  assert.equal((await fetch(`${base}/s/2.png`)).status, 404);
});

test("the moderator can give a waiting post its words when listing it", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  await game.signup("ada");
  const sent = (await game.submit(0, { link: link(600), bigAccount: true }, 10)) as any;
  assert.equal(sent.ok, true, JSON.stringify(sent));
  const id = (game.queue(20) as any).queue[0].id;
  assert.equal((await game.approve(id, { realIf: "the thing it hints at is announced", half: 86400 }, 30, "  something is coming  ")).ok, true);
  const ticker = ((await game.view(40)) as any).markets[0].ticker;
  assert.equal(game.share(ticker)?.text, "something is coming");
});

test("one player cannot flood the game: changes are limited per minute, and another player is not held up", async (t) => {
  const { serve, CHANGES_PER_MINUTE } = await import("../src/perphttp.ts");
  const game = await open();
  const server = serve(game, () => 100, "k").listen(0);
  t.after(() => { server.close(); game.stop(); });
  await new Promise((r) => server.once("listening", r));
  const base = `http://localhost:${(server.address() as any).port}`;
  const ada = (await game.signup("ada")) as any, bob = (await game.signup("bob")) as any;
  assert.equal((await game.addByModerator({ link: link(600), realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  const post = (token: string, path: string, body: unknown) => fetch(base + path, { method: "POST", headers: { "content-type": "application/json", authorization: `Bearer ${token}` }, body: JSON.stringify(body) });
  const statuses: number[] = [];
  for (let i = 0; i < CHANGES_PER_MINUTE + 5; i++) statuses.push((await post(ada.token, "/api/fund", { market: 0, amount: 1_000_000 })).status);
  assert.equal(statuses.filter((x) => x === 200).length, CHANGES_PER_MINUTE);
  assert.equal(statuses.filter((x) => x === 429).length, 5);
  assert.match(((await (await post(ada.token, "/api/fund", { market: 0, amount: 1_000_000 })).json()) as any).error, /Slow down/);
  // A price preview is counted apart, and bob is not affected.
  assert.equal((await post(ada.token, "/api/quote", { market: 0, size: 1_000_000 })).status, 200);
  assert.equal((await post(bob.token, "/api/fund", { market: 0, amount: 1_000_000 })).status, 200);
});

test("the game keeps what players just did, newest first, without the house, and does not send it to the page", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  await game.signup("ada");
  await game.signup("bob");
  assert.equal((await game.addByModerator({ link: link(600), realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  await game.fund(0, 0, 1000 * 1_000_000, 10);
  await game.trade(0, 0, 5_000_000, 20);
  await game.fund(1, 0, 1000 * 1_000_000, 30);
  await game.trade(1, 0, -2_000_000, 40);
  const acts = game.recent(100) as any;
  assert.equal("activity" in ((await game.view(100)) as any), false);
  assert.deepEqual(acts.map((a: any) => [a.name, a.what, a.ticker, a.ago]), [["bob", "sold", "BIGACCOUNT", 60], ["ada", "bought", "BIGACCOUNT", 80]]);
  // The money that changed hands is the engine's figure: about 5 units at an index near 15, and never negative.
  assert.ok(Number(acts[1].paid) > 70 * 1_000_000 && Number(acts[1].paid) < 90 * 1_000_000, String(acts[1].paid));
  assert.ok(Number(acts[0].paid) > 0, String(acts[0].paid));
});

test("a player can suggest what would prove a post real; the moderator sees it and still sets the terms", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  await game.signup("ada");
  assert.equal((await game.submit(0, { link: link(600), bigAccount: true, suggest: "  they announce it on their own account  " }, 10)).ok, true);
  const q = (game.queue(20) as any).queue[0];
  assert.equal(q.suggest, "they announce it on their own account");
  // The suggestion is not the terms: the moderator's own words are what the market gets.
  assert.equal((await game.approve(q.id, { realIf: "the company announces the product", half: 86400 }, 30)).ok, true);
  assert.equal(((await game.view(40)) as any).markets[0].real_if, "the company announces the product");
});

test("a look-alike of a taken name is taken; requests that cannot be read are the caller's fault, not a crash", async (t) => {
  const { serve } = await import("../src/perphttp.ts");
  const { skeleton } = await import("../src/perpgame.ts");
  const game = await open();
  const server = serve(game, () => 100, "k").listen(0);
  t.after(() => { server.close(); game.stop(); });
  await new Promise((r) => server.once("listening", r));
  const base = `http://localhost:${(server.address() as any).port}`;
  const ada = (await game.signup("atomique")) as any;
  // Cyrillic а and о, full-width letters, a zero for an o, dots and spaces: all read as the same name.
  for (const fake of ["аtomique", "atоmique", "ａｔｏｍｉｑｕｅ", "at0mique", "a.t.o.m.i.q.u.e", "Atomique", "ato mique"]) {
    assert.equal(skeleton(fake), skeleton("atomique"), fake);
    assert.match(((await game.signup(fake)) as any).error ?? "", /taken/, fake);
  }
  assert.equal((await game.signup("atomic")).ok, true);
  assert.match(((await game.signup("аdmin")) as any).error ?? "", /kept for the game/); // Cyrillic а

  assert.equal((await game.addByModerator({ link: link(600), realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  const post = (path: string, body: string) => fetch(base + path, { method: "POST", headers: { "content-type": "application/json", authorization: `Bearer ${ada.token}` }, body });
  assert.equal((await post("/api/trade", "{nope")).status, 400);
  assert.equal((await post("/api/quote", JSON.stringify({ market: 0, size: 1e15 }))).status, 400);
  const tooMuch = await post("/api/fund", JSON.stringify({ market: 0, amount: 20_000 * 1_000_000 }));
  assert.match(((await tooMuch.json()) as any).error, /do not have that much/);
  // A link checker's HEAD gets the page's headers, not "not found", and is not counted as a visit.
  const head = await fetch(`${base}/`, { method: "HEAD" });
  assert.deepEqual([head.status, head.headers.get("content-type")], [200, "text/html; charset=utf-8"]);
  // The game still answers after all that.
  assert.equal((await fetch(`${base}/api/state`)).status, 200);
});

test("the moderator can make a test player place random bets: ordinary deposits and trades, within the wallet", async (t) => {
  const game = await open();
  t.after(() => game.stop());
  await game.signup("solana");
  await game.signup("ada");
  for (const n of [600, 700, 800]) assert.equal((await game.addByModerator({ link: `https://x.com/acct${n}/status/${String(link(n)).split("/").pop()}`, realIf: "the thing it hints at is announced", half: 86400 }, 0)).ok, true);
  assert.match(((await game.randomBets("nobody", 3, 10)) as any).error, /No player/);
  // A fixed sequence in place of chance, so the test is the same every time.
  let n = 0; const seq = [0.1, 0.2, 0.3, 0.9, 0.8, 0.5, 0.5, 0.4, 0.6, 0.7, 0.2, 0.9];
  const r = (await game.randomBets("Solana", 4, 20, () => seq[n++ % seq.length])) as any;
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.ok(r.placed.length >= 2 && r.placed.every((p: string) => /^(long|short) ACCT\d+-USDC with [\d,]+$/.test(p)), JSON.stringify(r.placed));
  const v = (await game.view(30, 0)) as any;
  assert.ok(Number(v.me.wallet) >= 0 && Number(v.me.wallet) < 10000 * U);
  assert.equal(v.markets.filter((m: any) => m.seat && Number(m.seat.pos) !== 0).length >= 1, true);
  assert.equal(game.recent(30).filter((a: any) => a.name === "solana").length, r.placed.length);
  // Nobody else was touched.
  assert.equal(Number(((await game.view(30, 1)) as any).me.wallet), 10000 * U);
});
