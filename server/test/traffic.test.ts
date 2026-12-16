import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Traffic, source } from "../src/traffic.ts";

const phone = "Mozilla/5.0 (iPhone; CPU iPhone OS 18_0 like Mac OS X) Mobile/15E148", desk = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/140";

test("where a visitor came from is a short name, never a full address", () => {
  assert.equal(source(undefined, "soon.test"), "direct");
  assert.equal(source("https://t.co/abc123", "soon.test"), "X");
  assert.equal(source("https://x.com/someone/status/1?secret=1", "soon.test"), "X");
  assert.equal(source("https://soon.test/#m=MERT", "soon.test"), "direct");
  assert.equal(source("https://news.example.org/a/long/path?q=private", "soon.test"), "news.example.org");
  assert.equal(source("not a link", "soon.test"), "direct");
});

test("opens, different visitors, phones, robots, sign-ups, traders and taps are counted per day and survive a restart", () => {
  const file = join(mkdtempSync(join(tmpdir(), "soon-traffic-")), "traffic.json");
  let now = Date.parse("2026-12-16T10:00:00Z");
  const t = new Traffic(file, undefined, () => now);
  t.open("1.1.1.1", "https://t.co/x", phone, "soon.test");
  t.open("1.1.1.1", "https://t.co/x", phone, "soon.test");
  t.open("2.2.2.2", undefined, desk, "soon.test");
  t.open("3.3.3.3", undefined, "Twitterbot/1.0", "soon.test");
  t.signup();
  t.trade(4); t.trade(4); t.trade(5);
  assert.equal(t.tap("1.1.1.1", "ball"), true);
  assert.equal(t.tap("1.1.1.1", "case"), true);
  assert.equal(t.tap("1.1.1.1", "anything else"), false);
  const want = { day: "2026-12-16", opens: 3, visitors: 2, phones: 1, robots: 1, signups: 1, traders: 2, trades: 3, ball: 1, case: 1, from: { X: 1, direct: 1 } };
  assert.deepEqual(t.view().days[0], want);

  // No network address is written to the file.
  const text = readFileSync(file, "utf8");
  for (const address of ["1.1.1.1", "2.2.2.2", "3.3.3.3"]) assert.equal(text.includes(address), false);

  // A restart the same day: the same visitor is not counted twice.
  const again = new Traffic(file, undefined, () => now);
  again.open("1.1.1.1", undefined, phone, "soon.test");
  assert.deepEqual(again.view().days[0], { ...want, opens: 4 });

  // The next day starts from zero, keeps yesterday's counts and forgets who came.
  now += 24 * 3600 * 1000;
  again.open("1.1.1.1", undefined, phone, "soon.test");
  const days = again.view().days;
  assert.deepEqual([days[0].day, days[0].visitors, days[1].day, days[1].visitors], ["2026-12-17", 1, "2026-12-16", 2]);
  assert.equal(JSON.parse(readFileSync(file, "utf8")).today.seen.length, 1);
});

test("taps are limited per address", () => {
  const t = new Traffic(undefined, undefined, () => 0);
  let ok = 0;
  for (let i = 0; i < 200; i++) if (t.tap("9.9.9.9", "ball")) ok++;
  assert.equal(ok, 120);
});
