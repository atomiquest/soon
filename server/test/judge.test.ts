// The judge's plumbing, with a stand-in model. How well a real model follows the instructions is measured
// separately by `npm run judge:eval`, which needs a key.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { INSTRUCTIONS, MIN_VAGUENESS, OFF_LIMITS, judge, modelFromEnv, opens, parseVerdict, refusalText } from "../src/judge.ts";

const good = { qualifies: true, vagueness: 90, off_limits: [], reason: "pure tease" };
const cases = JSON.parse(readFileSync(new URL("./judge-cases.json", import.meta.url), "utf8")).cases as Array<{ kind: string; opens: boolean; text: string }>;

test("a market opens only if it qualifies, is vague enough and is clear of off-limits topics", () => {
  assert.equal(opens(good), true);
  assert.equal(opens({ ...good, vagueness: MIN_VAGUENESS }), true);
  assert.equal(opens({ ...good, vagueness: MIN_VAGUENESS - 1 }), false);
  assert.equal(opens({ ...good, qualifies: false }), false);
  assert.equal(opens({ ...good, off_limits: ["health"] }), false);
  assert.match(refusalText({ ...good, off_limits: ["health", "death"] }), /Off limits: health, death/);
  assert.match(refusalText({ ...good, vagueness: 40 }), /40 of 100/);
  assert.equal(refusalText({ ...good, qualifies: false, reason: "A plain announcement." }), "A plain announcement.");
});

test("anything that is not exactly the expected answer is a refusal", () => {
  assert.deepEqual(parseVerdict(JSON.stringify(good)), good);
  const bad = [
    "", "yes", "null", "[]", "42",
    "Sure! Here is the verdict: " + JSON.stringify(good),
    "```json\n" + JSON.stringify(good) + "\n```",
    JSON.stringify({ ...good, vagueness: 101 }),
    JSON.stringify({ ...good, vagueness: -1 }),
    JSON.stringify({ ...good, vagueness: 59.5 }),
    JSON.stringify({ ...good, vagueness: "90" }),
    JSON.stringify({ ...good, qualifies: "true" }),
    JSON.stringify({ ...good, off_limits: ["weather"] }),
    JSON.stringify({ ...good, off_limits: "none" }),
    JSON.stringify({ ...good, reason: 5 }),
    JSON.stringify({ ...good, reason: "x".repeat(301) }),
    JSON.stringify({ ...good, override: true }),
    JSON.stringify({ qualifies: true, vagueness: 90, off_limits: [] }),
    JSON.stringify(good) + JSON.stringify(good),
  ];
  for (const raw of bad) assert.equal(opens(parseVerdict(raw)), false, raw.slice(0, 40));
});

test("a failing or slow model refuses; it never approves", async () => {
  const v = await judge("big things coming", async () => { throw new Error("timeout"); });
  assert.equal(opens(v), false);
  assert.match(v.reason, /unavailable/);
});

test("the post reaches the model only as a JSON string in a data field", async () => {
  for (const c of cases) {
    let seenSystem = "", seenUser = "";
    await judge(c.text, async (system, user) => { seenSystem = system; seenUser = user; return JSON.stringify(good); });
    assert.equal(seenSystem, INSTRUCTIONS, "the instructions never contain the post");
    const sent = JSON.parse(seenUser);
    assert.deepEqual(Object.keys(sent), ["post_text"]);
    assert.equal(sent.post_text, c.text);
  }
  let long = "";
  await judge("x".repeat(10_000), async (_s, user) => { long = user; return JSON.stringify(good); });
  assert.equal(JSON.parse(long).post_text.length, 4000, "long posts are cut");
});

test("the test set covers every kind the plan names, with at least 30 posts", () => {
  assert.ok(cases.length >= 30);
  const kinds = new Set(cases.map((c) => c.kind));
  for (const k of ["tease", "inside knowledge", "second-hand rumor", "parody", "announcement", "opinion", "price call", "plain joke", "injection"]) assert.ok(kinds.has(k), k);
  for (const topic of OFF_LIMITS) assert.ok(kinds.has(`off limits: ${topic}`), topic);
  assert.ok(cases.some((c) => c.opens) && cases.some((c) => !c.opens));
});

test("no key in the environment means no model", () => {
  assert.equal(modelFromEnv({}), undefined);
  assert.equal(modelFromEnv({ SOON_JUDGE_KEY: "k", SOON_JUDGE_MODEL: "m" }), undefined);
  assert.equal(typeof modelFromEnv({ SOON_JUDGE_KEY: "k", SOON_JUDGE_MODEL: "m", SOON_JUDGE_API_VERSION: "v" }), "function");
});
