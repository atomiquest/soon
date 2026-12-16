// Run the S👀N server: the SOON index game (docs/soon-perp.md).
//   SOON_ENGINE  path to the soon-perp binary      (default ../.lake/build/bin/soon-perp, .exe on Windows)
//   SOON_DATA    where the event log is kept       (default ./data)
//   SOON_PORT    HTTP port                         (default: PORT if the host sets it, else 8787)
//   SOON_SPEED   game seconds per real second      (default 1; 600 makes a day last 2.4 minutes, for demos)
//   SOON_ADMIN   the moderator's key               (default: none, and then nobody can list a post)
//   SOON_STORE_REPO, SOON_STORE_TOKEN             keep the saved game in a private GitHub repository (store.ts)
//   SOON_JUDGE_KEY, SOON_JUDGE_MODEL, SOON_JUDGE_API_VERSION   optional AI advice for the moderator (judge.ts)
import { join } from "node:path";
import { readFileSync } from "node:fs";
import { PerpGame, perpBinary } from "./perpgame.ts";
import { modelFromEnv } from "./judge.ts";
import { serve } from "./perphttp.ts";
import { githubStore, keepSaved, restore, storeFromEnv } from "./store.ts";
import { Traffic } from "./traffic.ts";

const binary = process.env.SOON_ENGINE ?? perpBinary();
const speed = Math.max(1, Number(process.env.SOON_SPEED ?? 1));
const port = Number(process.env.SOON_PORT ?? process.env.PORT ?? 8787);
const dataDir = process.env.SOON_DATA ?? "data";
const log = join(dataDir, "events.jsonl");

// On a host without a lasting disk, the saved game lives in a private GitHub repository.
const store = storeFromEnv();
const saver = store ? keepSaved(store, log) : undefined;
const restored = store ? await restore(store, log) : undefined;
// The moderator's visitor counts: a second small file, saved the same way but lazily (every two minutes).
const trafficFile = join(dataDir, "traffic.json");
const trafficStore = store ? githubStore(process.env.SOON_STORE_REPO!, process.env.SOON_STORE_TOKEN!, "traffic.json") : undefined;
const trafficSaver = trafficStore ? keepSaved(trafficStore, trafficFile, 120_000) : undefined;
if (trafficStore) await restore(trafficStore, trafficFile).catch((e) => console.error("The visitor counts could not be fetched:", e instanceof Error ? e.message : e));
const traffic = new Traffic(trafficFile, () => trafficSaver?.changed());
const game = await PerpGame.open(dataDir, binary, { judgeModel: modelFromEnv(), onSaved: (urgent) => saver?.changed(!urgent) });

// The game clock never goes backwards. In real time (speed 1) it is the time since the game began, so a
// restart or a sleeping host does not stop it: the index keeps bleeding. Sped up, it continues from the last
// recorded time.
const base = game.lastNow;
const started = Date.now();
const realTime = speed === 1 && game.epoch > 0;
const clock = () => (realTime ? Math.max(base, Math.floor(Date.now() / 1000) - game.epoch) : base + Math.floor(((Date.now() - started) / 1000) * speed));

for (const signal of ["SIGTERM", "SIGINT"] as const) {
  process.once(signal, () => {
    void Promise.all([saver ? saver.flush() : Promise.resolve(true), trafficSaver ? trafficSaver.flush() : Promise.resolve(true)]).then(([saved]) => {
      if (!saved) console.error("The last changes could not be saved before stopping.");
      game.stop();
      process.exit(0);
    });
  });
}

// Starter posts (server/seed.json): listed by the house at start if they have no market yet this season, so a
// new visitor does not find an empty site. The moderator can remove any of them. One that cannot be listed
// (too old, or the season is over) is skipped with a line in the log.
const listStarters = async (): Promise<void> => {
  try {
    const seeds = JSON.parse(readFileSync(new URL("../seed.json", import.meta.url), "utf8")) as Array<{ link: string; text?: string; real_if: string; half: number; opening?: number }>;
    for (const seed of seeds) {
      if (game.hasPost(seed.link)) { game.retext(seed.link, seed.real_if); continue; }
      const r = await game.addByModerator({ link: seed.link, text: seed.text, realIf: seed.real_if, half: seed.half, opening: seed.opening }, clock());
      console.log(r.ok ? `Starter post listed: ${seed.link}` : `Starter post skipped (${r.error}): ${seed.link}`);
    }
  } catch (e) {
    if ((e as { code?: string }).code !== "ENOENT") console.error("seed.json could not be read:", e instanceof Error ? e.message : e);
  }
};
await listStarters();

// The timer: marks follow prices, leveraged longs are liquidated, faded markets settle. Every 5 game minutes,
// and once at start to catch up after a sleep.
const TICK_EVERY = 300;
// When a tick ends the season, the starter posts are listed again for the new one.
const tick = () => void game.tick(clock()).then((r) => ((r as { season_ended?: number }).season_ended === undefined ? undefined : listStarters())).catch((e) => console.error("tick failed:", e));
tick();
setInterval(tick, Math.max(1000, (TICK_EVERY / speed) * 1000));

serve(game, clock, process.env.SOON_ADMIN, traffic).listen(port, () => {
  console.log(`S👀N (play money) on http://localhost:${port}  speed x${speed}`);
  console.log(store ? `Saved game: kept in ${process.env.SOON_STORE_REPO} (${restored === "fetched" ? "fetched from there" : restored === "new" ? "none yet, starting a new game" : "using the copy on this machine"}).` : "Saved game: on this machine only. On a host without a lasting disk, set SOON_STORE_REPO and SOON_STORE_TOKEN.");
  console.log(process.env.SOON_ADMIN ? `Posts are listed and ruled by the moderator on the #admin page.${modelFromEnv() ? " The judge advises on the text." : " No judge key, so no AI advice."}` : "No SOON_ADMIN key is set: nobody can list a post.");
});
