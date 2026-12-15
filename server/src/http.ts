// The HTTP API the web app talks to. JSON in, JSON out. Sign-in is a stub: a name gets a token.
import { createServer } from "node:http";
import type { IncomingMessage, Server, ServerResponse } from "node:http";
import { readFileSync } from "node:fs";
import type { Game, Result } from "./game.ts";

// The web app is one static page.
const page = () => readFileSync(new URL("../public/index.html", import.meta.url));

const readJson = (req: IncomingMessage): Promise<Record<string, unknown>> =>
  new Promise((resolve, reject) => {
    let body = "";
    req.on("data", (chunk) => {
      body += chunk;
      if (body.length > 10_000) reject(new Error("too large"));
    });
    req.on("end", () => {
      try {
        resolve(body ? (JSON.parse(body) as Record<string, unknown>) : {});
      } catch {
        reject(new Error("bad json"));
      }
    });
  });

const wholeNumber = (v: unknown, allowNegative = false): number | undefined =>
  typeof v === "number" && Number.isSafeInteger(v) && (allowNegative || v >= 0) ? v : undefined;

export function serve(game: Game, clock: () => number, adminKey?: string): Server {
  return createServer(async (req, res) => {
    const send = (status: number, body: unknown) => {
      res.writeHead(status, { "content-type": "application/json", "cache-control": "no-store" });
      res.end(JSON.stringify(body));
    };
    const done = (r: Result) => send(r.ok ? 200 : 400, r);
    try {
      const url = new URL(req.url ?? "/", "http://localhost");
      const token = req.headers.authorization?.replace(/^Bearer /, "");
      const player = game.playerOf(token);
      const route = `${req.method} ${url.pathname}`;

      if (route === "GET /" || route === "GET /index.html") {
        res.writeHead(200, {
          "content-type": "text/html; charset=utf-8",
          "cache-control": "no-store",
          "content-security-policy": "default-src 'self'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src https://fonts.gstatic.com; script-src 'self' 'unsafe-inline'; img-src 'self' data:",
        });
        return res.end(page());
      }
      if (route === "GET /api/state") return send(200, await game.view(clock(), player));
      if (route === "POST /api/signup") {
        const body = await readJson(req);
        return done(await game.signup(String(body.name ?? "")));
      }
      if (route === "GET /api/admin/queue") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        return send(200, game.queue(clock()));
      }
      if (route === "POST /api/admin/approve" || route === "POST /api/admin/reject") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        const b = await readJson(req);
        const id = wholeNumber(b.id);
        if (id === undefined) return send(400, { ok: false, error: "Which post?" });
        if (route.endsWith("/reject")) return done(await game.reject(id, clock()));
        return done(await game.approve(id, { counters: { replies: Number(b.replies), reposts: Number(b.reposts), quotes: Number(b.quotes ?? 0) } }, clock()));
      }
      if (route === "POST /api/admin/post") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        const b = await readJson(req);
        return done(await game.addByModerator({ link: String(b.link ?? ""), counters: { replies: Number(b.replies), reposts: Number(b.reposts), quotes: Number(b.quotes ?? 0) }, text: typeof b.text === "string" ? b.text : undefined }, clock()));
      }
      if (route === "POST /api/admin/report") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        const b = await readJson(req);
        const target = wholeNumber(b.market);
        if (target === undefined) return send(400, { ok: false, error: "Which market?" });
        return done(await game.moderatorReport(target, { replies: Number(b.replies), reposts: Number(b.reposts), quotes: Number(b.quotes ?? 0) }, clock()));
      }
      if (route === "POST /api/admin/reset") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        return done(await game.reset(clock()));
      }
      if (route === "POST /api/admin/block") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        return done(await game.block(String((await readJson(req)).author ?? "")));
      }
      if (route === "POST /api/admin/remove") {
        if (!adminKey || token !== adminKey) return send(403, { ok: false, error: "Admins only." });
        const target = wholeNumber((await readJson(req)).market);
        if (target === undefined) return send(400, { ok: false, error: "Which market?" });
        return done(await game.remove(target, clock()));
      }
      if (req.method !== "POST") return send(404, { ok: false, error: "Not found." });
      if (player === undefined) return send(401, { ok: false, error: "Sign up first." });

      const body = await readJson(req);
      const market = wholeNumber(body.market);
      if (route === "POST /api/submit") return done(await game.submit(player, String(body.link ?? ""), clock()));
      // Quotes are not shown on every view of a post, so they may be left out: 0 then.
      const counted = () => ({ replies: Number(body.replies), reposts: Number(body.reposts), quotes: Number(body.quotes ?? 0) });
      if (route === "POST /api/post") {
        return done(await game.submitOwn(player, { link: String(body.link ?? ""), counters: counted(), text: typeof body.text === "string" ? body.text : undefined, bigAccount: body.big === true }, clock()));
      }
      if (market === undefined) return send(400, { ok: false, error: "Which market?" });
      if (route === "POST /api/fund" || route === "POST /api/defund") {
        const amount = wholeNumber(body.amount);
        if (amount === undefined || amount === 0) return send(400, { ok: false, error: "Amount must be a positive whole number of millionths." });
        return done(await (route.endsWith("/fund") ? game.fund(player, market, amount, clock()) : game.defund(player, market, amount, clock())));
      }
      if (route === "POST /api/report") return done(await game.report(player, market, counted(), clock()));
      if (route === "POST /api/cashout") return done(await game.cashOut(player, market, clock()));
      if (route === "POST /api/trade") {
        const size = wholeNumber(body.size, true);
        if (size === undefined || size === 0) return send(400, { ok: false, error: "Size must be a nonzero whole number of millionths." });
        return done(await game.trade(player, market, size, clock()));
      }
      return send(404, { ok: false, error: "Not found." });
    } catch (e) {
      send(500, { ok: false, error: e instanceof Error ? e.message : "Server error." });
    }
  });
}
