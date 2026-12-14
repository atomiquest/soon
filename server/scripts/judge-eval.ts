// Run the labeled posts in test/judge-cases.json through the real model and report how many it gets right.
// Needs SOON_JUDGE_KEY, SOON_JUDGE_MODEL and SOON_JUDGE_API_VERSION. Usage: npm run judge:eval
import { readFileSync } from "node:fs";
import { judge, modelFromEnv, opens, refusalText } from "../src/judge.ts";

const model = modelFromEnv();
if (!model) {
  console.error("Set SOON_JUDGE_KEY, SOON_JUDGE_MODEL and SOON_JUDGE_API_VERSION first.");
  process.exit(2);
}
const cases = JSON.parse(readFileSync(new URL("../test/judge-cases.json", import.meta.url), "utf8")).cases as Array<{ kind: string; opens: boolean; text: string }>;
let right = 0;
const byKind = new Map<string, [number, number]>();
for (const c of cases) {
  const v = await judge(c.text, model);
  const got = opens(v);
  const ok = got === c.opens;
  if (ok) right += 1;
  const tally = byKind.get(c.kind) ?? [0, 0];
  byKind.set(c.kind, [tally[0] + (ok ? 1 : 0), tally[1] + 1]);
  if (!ok) console.log(`WRONG  [${c.kind}] expected ${c.opens ? "open" : "refuse"}, got ${got ? "open" : "refuse"} (vagueness ${v.vagueness}; ${refusalText(v) || v.reason})\n       ${JSON.stringify(c.text)}`);
}
console.log("");
for (const [kind, [ok, n]] of byKind) console.log(`${String(ok).padStart(2)}/${n}  ${kind}`);
console.log(`\n${right} of ${cases.length} correct`);
process.exit(right === cases.length ? 0 : 1);
