// The door to the engine reads whole numbers of any size exactly, and the fuzzer's checks hold on a short run.
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { Engine, parseReply } from "../src/engine.ts";
import { perpBinary } from "../src/perpgame.ts";

const binary = perpBinary();

test("a reply's 20-digit value is read back exactly", () => {
  const r = parseReply('{"ok":true,"cost":12345678901234567890,"paid":-98765432109876543210,"edge":[999999999999999,1000000000000000,-1000000000000000],"error":"said 12345678901234567890 \\" and 11112222333344445555"}');
  assert.equal(r.cost, "12345678901234567890");
  assert.equal(r.paid, "-98765432109876543210");
  // Fifteen digits is still a number; sixteen is kept as its digits.
  assert.deepEqual(r.edge, [999999999999999, "1000000000000000", "-1000000000000000"]);
  // Digits inside a string are left alone.
  assert.equal(r.error, 'said 12345678901234567890 " and 11112222333344445555');
  assert.equal(BigInt(r.cost as string) + 1n, 12345678901234567891n);
});

test("the real binary's 20-digit answer comes through the door digit for digit", async (t) => {
  const engine = new Engine(binary);
  t.after(() => engine.stop());
  await engine.send({ cmd: "add_player" });
  await engine.send({ cmd: "open_market", now: 0, spotter: 0, opening: 15_000_000 });
  // An absurd size: fifty million units. The engine answers with a cost of twenty digits.
  const quote = { cmd: "quote", now: 0, market: 0, size: 50_000_000_000_000 };
  const reply = await engine.send(quote);
  assert.equal(reply.ok, true);
  const lines = execFileSync(binary, { input: ['{"cmd":"add_player"}', '{"cmd":"open_market","now":0,"spotter":0,"opening":15000000}', JSON.stringify(quote)].join("\n") + "\n", encoding: "utf8" }).trim().split("\n");
  const digits = /"cost":(\d+)/.exec(lines[2]!)![1]!;
  assert.equal(digits.length, 20);
  assert.equal(reply.cost, digits);
  assert.equal(reply.paid, /"paid":(\d+)/.exec(lines[2]!)![1]);
});

test("the state can still be read when the game's totals pass sixteen digits", async (t) => {
  const engine = new Engine(binary);
  t.after(() => engine.stop());
  await engine.send({ cmd: "add_player" });
  // Each market mints a million play USDC for the house: a thousand of them is 10^15 millionths.
  for (let k = 0; k < 1001; k++) await engine.send({ cmd: "open_market", now: 0, spotter: 0, opening: 15_000_000 });
  const state = await engine.send({ cmd: "state", now: 0 });
  assert.equal(state.ok, true);
  assert.equal(state.conserved, true);
  // 10,000 for the player, and 250 for the spotter and a million for the house at each of 1,001 markets.
  assert.equal(state.minted, String(10_000_000_000n + 1001n * (250_000_000n + 1_000_000_000_000n)));
  assert.equal((state.markets as unknown[]).length, 1001);
});

test("the fuzzer: a short fixed run through the real binary holds every check", () => {
  const out = execFileSync(process.execPath, ["scripts/fuzz-perp.ts", "--seed", "1", "--steps", "400", "--binary", binary], { encoding: "utf8" });
  assert.match(out, /^ok   seed 1: /);
});
