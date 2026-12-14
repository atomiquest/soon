// Run the S👀N lite server with fake heat.
//   SOON_ENGINE  path to the soon-engine binary   (default ../.lake/build/bin/soon-engine, .exe on Windows)
//   SOON_DATA    where the event log is kept       (default ./data)
//   SOON_PORT    HTTP port                         (default 8787)
//   SOON_SPEED   game seconds per real second      (default 1; 90 makes a 12-hour market last 8 minutes)
//   SOON_ADMIN   key for POST /api/admin/reset     (default: admin routes off)
import { defaultBinary } from "./engine.ts";
import { Game } from "./game.ts";
import { modelFromEnv } from "./judge.ts";
import { serve } from "./http.ts";

const binary = process.env.SOON_ENGINE ?? defaultBinary();
const speed = Math.max(1, Number(process.env.SOON_SPEED ?? 1));
const port = Number(process.env.SOON_PORT ?? 8787);

// The judge is connected only if its three variables are set (see judge.ts). There is no source of real posts
// yet (issue L5), so for now it has nothing to judge.
const game = await Game.open(process.env.SOON_DATA ?? "data", binary, { judgeModel: modelFromEnv() });

// The game clock never goes backwards: after a restart it continues from the last recorded time.
const base = game.lastNow;
const started = Date.now();
const clock = () => base + Math.floor(((Date.now() - started) / 1000) * speed);

const READING_EVERY = 1800; // game seconds between readings: 30 minutes
setInterval(() => void game.tick(clock()).catch((e) => console.error("tick failed:", e)), (READING_EVERY / speed) * 1000);

serve(game, clock, process.env.SOON_ADMIN).listen(port, () => {
  console.log(`S👀N lite (play money, fake heat) on http://localhost:${port}  speed x${speed}`);
});
