// The X source against responses of the shape X documents for GET /2/tweets/{id}. No network.
import { test } from "node:test";
import assert from "node:assert/strict";
import { xFromEnv, xPosts } from "../src/xsource.ts";

const NOW = Date.parse("2026-12-14T12:00:00Z");
const post = (over: Record<string, unknown> = {}) => ({
  data: { id: "1868000000000000001", text: "big things coming", created_at: "2026-12-14T11:40:00.000Z", author_id: "44196397",
    public_metrics: { retweet_count: 72, reply_count: 279, like_count: 1500, quote_count: 40, bookmark_count: 3, impression_count: 116000 }, ...over },
  includes: { users: [{ id: "44196397", username: "bigaccount", name: "Big Account", public_metrics: { followers_count: 250000, following_count: 10 } }] },
});

function harness(replies: Array<{ status?: number; body?: unknown; throws?: boolean }>, dailyReads?: number) {
  const calls: Array<{ url: string; auth: string }> = [];
  const logs: string[] = [];
  let now = NOW;
  const source = xPosts({
    bearer: "secret-token", dailyReads, clock: () => now, log: (m) => logs.push(m),
    fetch: async (url, init) => {
      calls.push({ url, auth: init.headers.authorization });
      const r = replies.shift() ?? { status: 500 };
      if (r.throws) throw new Error("network down");
      return { ok: (r.status ?? 200) === 200, status: r.status ?? 200, json: async () => r.body };
    },
  });
  return { source, calls, logs, advance: (ms: number) => { now += ms; } };
}

test("a link becomes a post: author by numeric id, age, top-level, text, and its first counters for free", async () => {
  const { source, calls } = harness([{ body: post() }]);
  const p = await source.lookup("https://x.com/bigaccount/status/1868000000000000001?s=20");
  assert.deepEqual(p, { id: "1868000000000000001", ticker: "BIGACCOUNT", label: "A post by @bigaccount", data: "X",
    author: { id: "44196397", handle: "bigaccount", followers: 250000 }, ageSeconds: 1200, isReply: false, text: "big things coming" });
  assert.equal(calls.length, 1);
  assert.ok(calls[0].url.startsWith("https://api.x.com/2/tweets/1868000000000000001?"));
  assert.match(calls[0].url, /tweet\.fields=created_at,public_metrics,author_id/);
  assert.match(calls[0].url, /expansions=author_id/);
  assert.equal(calls[0].auth, "Bearer secret-token");
  assert.deepEqual(await source.counters("1868000000000000001", 0), { replies: 279, reposts: 72, quotes: 40 });
  assert.equal(calls.length, 1, "the opening counters came with the lookup");
});

test("only x.com and twitter.com status links are read; nothing else costs a request", async () => {
  const { source, calls } = harness([]);
  for (const link of ["", "test:slow-burn", "https://x.com/bigaccount", "https://evil.example/x.com/a/status/1868000000000000001",
    "https://x.com.evil.example/a/status/1868000000000000001", "https://x.com/a/status/abc", "javascript:alert(1)"]) {
    assert.equal(await source.lookup(link), undefined, link);
  }
  assert.equal(calls.length, 0);
  const ok = harness([{ body: post() }, { body: post() }]);
  assert.ok(await ok.source.lookup("https://twitter.com/bigaccount/status/1868000000000000001"));
  assert.ok(await ok.source.lookup("http://mobile.x.com/bigaccount/status/1868000000000000001/photo/1"));
});

test("replies and plain reposts are marked; a quote post is not", async () => {
  const reply = harness([{ body: post({ in_reply_to_user_id: "12" }) }]);
  assert.equal((await reply.source.lookup("https://x.com/a/status/1868000000000000001"))?.isReply, true);
  const repost = harness([{ body: post({ referenced_tweets: [{ type: "retweeted", id: "5" }] }) }]);
  assert.equal((await repost.source.lookup("https://x.com/a/status/1868000000000000001"))?.isReply, true);
  const quote = harness([{ body: post({ referenced_tweets: [{ type: "quoted", id: "5" }] }) }]);
  assert.equal((await quote.source.lookup("https://x.com/a/status/1868000000000000001"))?.isReply, false);
});

test("a later reading asks for the counters only; errors, rate limits and odd answers give no reading", async () => {
  const { source, calls, logs } = harness([
    { body: { data: { id: "9", public_metrics: { retweet_count: 80, reply_count: 300, quote_count: 44 } } } },
    { status: 429 }, { status: 404 }, { throws: true },
    { body: { data: { id: "9", public_metrics: { retweet_count: -1, reply_count: 300, quote_count: 44 } } } },
    { body: { errors: [{ title: "Not Found Error" }] } },
  ]);
  assert.deepEqual(await source.counters("9", 1800), { replies: 300, reposts: 80, quotes: 44 });
  assert.match(calls[0].url, /\/2\/tweets\/9\?tweet\.fields=public_metrics$/);
  for (let i = 0; i < 5; i++) assert.equal(await source.counters("9", 3600), undefined);
  assert.ok(logs.some((l) => /429/.test(l)) && logs.some((l) => /network down/.test(l)));
  assert.ok(!logs.join(" ").includes("secret-token"), "the token is never logged");
});

test("a post that is incomplete in any way is not a post", async () => {
  for (const body of [{}, { data: { id: "other" } }, post({ created_at: "not a date" }), post({ public_metrics: undefined }),
    { ...post(), includes: { users: [] } }, { ...post(), includes: { users: [{ id: "44196397", username: "bigaccount" }] } }]) {
    const { source } = harness([{ body }]);
    assert.equal(await source.lookup("https://x.com/a/status/1868000000000000001"), undefined);
  }
});

test("the daily read budget stops requests, and starts again the next day", async () => {
  const { source, calls, logs, advance } = harness([{ body: post() }, { body: post() }, { body: post() }], 2);
  assert.ok(await source.lookup("https://x.com/a/status/1868000000000000001"));
  assert.ok(await source.lookup("https://x.com/a/status/1868000000000000001"));
  assert.equal(await source.lookup("https://x.com/a/status/1868000000000000001"), undefined);
  assert.equal(calls.length, 2, "the third was not sent");
  assert.ok(logs.some((l) => /budget/.test(l)));
  advance(24 * 3600 * 1000);
  assert.ok(await source.lookup("https://x.com/a/status/1868000000000000001"));
  assert.equal(calls.length, 3);
});

test("no token in the environment means no X source", () => {
  assert.equal(xFromEnv({}), undefined);
  assert.equal(xFromEnv({ SOON_X_BEARER: "t" })?.name, "x");
});
