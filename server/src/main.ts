// Run the S👀N lite server.
//   SOON_ENGINE  path to the soon-engine binary   (default ../.lake/build/bin/soon-engine, .exe on Windows)
//   SOON_DATA    where the event log is kept       (default ./data)
//   SOON_PORT    HTTP port                         (default 8787)
//   SOON_SPEED   game seconds per real second      (default 1; 90 makes a 12-hour market last 8 minutes)
//   SOON_ADMIN   key for the admin routes           (default: admin routes off)
//   SOON_OWN_POSTS  0 stops players adding posts themselves (default: on)
//   SOON_MODERATE   1: a post a player adds waits for the admin to approve it (default: on when SOON_ADMIN is set)
//   SOON_X_BEARER, SOON_X_DAILY_READS             real posts from X (see xsource.ts)
//   SOON_JUDGE_KEY, SOON_JUDGE_MODEL, SOON_JUDGE_API_VERSION   the judge (see judge.ts)
import { defaultBinary } from "./engine.ts";
import { Game } from "./game.ts";
import { modelFromEnv } from "./judge.ts";
import { testPosts } from "./sources.ts";
import { xFromEnv } from "./xsource.ts";
import { serve } from "./http.ts";

const binary = process.env.SOON_ENGINE ?? defaultBinary();
const speed = Math.max(1, Number(process.env.SOON_SPEED ?? 1));
const port = Number(process.env.SOON_PORT ?? 8787);

// Real posts need two things from the environment: an X bearer token (xsource.ts) and the judge's three
// variables (judge.ts). With either missing, the game runs on the test posts alone.
const x = xFromEnv();
// Players can add posts themselves, typing in the numbers, unless SOON_OWN_POSTS=0.
const manualPosts = process.env.SOON_OWN_POSTS !== "0";
// With an admin key set, those posts wait for the admin to approve them, unless SOON_MODERATE=0.
const moderated = manualPosts && (process.env.SOON_MODERATE ?? (process.env.SOON_ADMIN ? "1" : "0")) === "1";
if (moderated && !process.env.SOON_ADMIN) throw new Error("SOON_MODERATE=1 needs SOON_ADMIN: nobody could approve posts.");
const game = await Game.open(process.env.SOON_DATA ?? "data", binary, { sources: x ? [testPosts, x] : [testPosts], judgeModel: modelFromEnv(), manualPosts, moderated });

// The game clock never goes backwards: after a restart it continues from the last recorded time.
const base = game.lastNow;
const started = Date.now();
const clock = () => base + Math.floor(((Date.now() - started) / 1000) * speed);

const READING_EVERY = 1800; // game seconds between readings: 30 minutes
setInterval(() => void game.tick(clock()).catch((e) => console.error("tick failed:", e)), (READING_EVERY / speed) * 1000);

serve(game, clock, process.env.SOON_ADMIN).listen(port, () => {
  console.log(`S👀N lite (play money) on http://localhost:${port}  speed x${speed}`);
  console.log(x && modelFromEnv() ? "Real posts: on (X and the judge are configured)." : `Real posts: off (${x ? "" : "no X token"}${!x && !modelFromEnv() ? ", " : ""}${modelFromEnv() ? "" : "no judge"}). Test posts only.`);
  console.log(!manualPosts ? "Adding your own posts is off (SOON_OWN_POSTS=0)." : moderated ? `Players can send in posts; each waits for you on the #admin page, where you enter its numbers and approve it. Only you update numbers.${modelFromEnv() ? " The judge advises on the text." : " No judge key, so no AI advice."}` : "Players can add their own posts and type in the numbers. Nobody approves them (no admin key, or SOON_MODERATE=0).");
  if (manualPosts && speed !== 1) console.warn("With posts added by players, time should be real: set SOON_SPEED=1.");
  if (x && speed !== 1) console.warn("Real posts are read in real time; SOON_SPEED should be 1.");
});
