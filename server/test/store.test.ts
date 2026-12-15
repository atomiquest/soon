// The saved game kept in a GitHub repository, against a stand-in for GitHub's contents API.
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, writeFileSync, appendFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { githubStore, keepSaved, restore, storeFromEnv } from "../src/store.ts";
import { PerpGame as Game, perpBinary } from "../src/perpgame.ts";

// One file with a version; a PUT with the wrong version is refused, as GitHub does.
function fakeGitHub() {
  const state = { text: undefined as string | undefined, sha: 0, puts: 0, fail: 0, calls: [] as string[] };
  const reply = (status: number, body: unknown) => ({ ok: status < 300, status, json: async () => body, text: async () => String(body) });
  const fetchFn = async (url: string, init: any = {}) => {
    state.calls.push(`${init.method} ${init.headers.accept}`);
    assert.equal(url, "https://api.github.com/repos/me/soon-data/contents/events.jsonl");
    assert.equal(init.headers.authorization, "Bearer t0ken");
    if (state.fail > 0) return state.fail--, reply(503, {});
    if (init.method === "GET") {
      if (state.text === undefined) return reply(404, {});
      return init.headers.accept.includes("raw") ? reply(200, state.text) : reply(200, { sha: `v${state.sha}`, content: "" });
    }
    const body = JSON.parse(init.body);
    if ((state.text === undefined) !== (body.sha === undefined) || (body.sha !== undefined && body.sha !== `v${state.sha}`)) return reply(state.text === undefined ? 422 : 409, {});
    state.text = Buffer.from(body.content, "base64").toString("utf8");
    state.puts++;
    return reply(200, { content: { sha: `v${++state.sha}` } });
  };
  return { state, fetchFn: fetchFn as any };
}

test("the store loads, saves, and recovers from a stale version; failures never look like an empty game", async () => {
  const gh = fakeGitHub();
  const store = githubStore("me/soon-data", "t0ken", "events.jsonl", gh.fetchFn);
  assert.equal(await store.load(), undefined, "nothing saved yet");
  await store.save("one\n");
  await store.save("one\ntwo 👀\n");
  assert.equal(gh.state.text, "one\ntwo 👀\n");
  assert.equal(await githubStore("me/soon-data", "t0ken", "events.jsonl", gh.fetchFn).load(), "one\ntwo 👀\n");

  gh.state.sha = 9; // someone else wrote: our version is stale
  await store.save("three\n");
  assert.equal(gh.state.text, "three\n");

  gh.state.fail = 1;
  await assert.rejects(store.load(), /could not be read/);
  gh.state.fail = 1;
  await assert.rejects(store.save("x"), /could not be saved/);
  assert.throws(() => githubStore("not a repo", "t"), /owner\/name/);
  assert.throws(() => storeFromEnv({ SOON_STORE_REPO: "me/soon-data" }), /both/);
  assert.equal(storeFromEnv({}), undefined);
});

test("a game played on one machine carries on on a fresh one", async (t) => {
  const gh = fakeGitHub();
  const binary = perpBinary();
  // A post id carries its time: this one is ten minutes old on the test's wall clock.
  const wall = 1_800_000_000, wallClock = () => wall;
  const link = `https://x.com/a/status/${(BigInt(wall - 600) * 1000n - 1288834974657n) << 22n}`;
  const warnings: string[] = [];

  const dirA = mkdtempSync(join(tmpdir(), "soon-"));
  const storeA = githubStore("me/soon-data", "t0ken", "events.jsonl", gh.fetchFn);
  assert.equal(await restore(storeA, join(dirA, "events.jsonl")), "new");
  const saverA = keepSaved(storeA, join(dirA, "events.jsonl"), 5, 20, (m) => warnings.push(m));
  const a = await Game.open(dirA, binary, { wallClock, onSaved: (urgent) => saverA.changed(!urgent) });
  t.after(() => a.stop());
  const ada = ((await a.signup("ada")) as any).player as number;
  gh.state.fail = 1; // one failed save in the middle is retried
  assert.equal((await a.addByModerator({ link, realIf: "Real if the product ships this week.", half: 86400 }, 100)).ok, true);
  assert.equal((await a.fund(ada, 0, 1000_000000, 200)).ok, true);
  assert.equal((await a.trade(ada, 0, 5_000000, 200)).ok, true);
  assert.equal(await saverA.flush(), true, "everything is saved before the server stops");
  assert.equal(warnings.length, 1, "the failed save was reported and tried again");
  assert.equal(gh.state.text, readFileSync(join(dirA, "events.jsonl"), "utf8"));
  assert.ok(gh.state.puts < 6, "changes close together are saved together");

  // A new machine with an empty disk.
  const dirB = mkdtempSync(join(tmpdir(), "soon-"));
  const storeB = githubStore("me/soon-data", "t0ken", "events.jsonl", gh.fetchFn);
  assert.equal(await restore(storeB, join(dirB, "events.jsonl")), "fetched");
  const b = await Game.open(dirB, binary, { wallClock });
  t.after(() => b.stop());
  assert.deepEqual(await b.view(300, ada), await a.view(300, ada));
  assert.equal(b.epoch, a.epoch);
  assert.ok(a.epoch > 1_700_000_000, "the game remembers when it began");
  assert.equal(await restore(storeB, join(dirB, "events.jsonl")), "local");

  // When GitHub stays down, stopping says so instead of pretending.
  appendFileSync(join(dirA, "events.jsonl"), "");
  saverA.changed();
  gh.state.fail = 5;
  assert.equal(await saverA.flush(), false);
  gh.state.fail = 0;
  assert.equal(await saverA.flush(), true);

  // If GitHub cannot be reached at start, the server must not start an empty game over the saved one.
  gh.state.fail = 1;
  await assert.rejects(restore(storeB, join(mkdtempSync(join(tmpdir(), "soon-")), "events.jsonl")), /could not be read/);
});
