// The HTTP API the SOON index web app talks to. JSON in, JSON out. Sign-in is a stub: a name gets a token.
import type { Traffic } from "./traffic.ts";
import { ballCard, marketCard, seasonCard } from "./card.ts";
import { gzipSync } from "node:zlib";
import { createServer } from "node:http";
import type { IncomingMessage, Server } from "node:http";
import { readFileSync } from "node:fs";
import type { PerpGame, Result } from "./perpgame.ts";

const page = () => readFileSync(new URL("../public/perp.html", import.meta.url));
/** The ball's answers, read from the page itself so the two cannot drift: [the word in its window, the full answer]. */
let answers: Array<[string, string]> | undefined;
export function ballAnswers(): Array<[string, string]> {
  if (!answers) {
    const found = /^const BALL = (\[\[.*\]\]);$/m.exec(page().toString("utf8"));
    answers = found ? (JSON.parse(found[1]) as Array<[string, string]>) : [];
  }
  return answers;
}
const picture = readFileSync(new URL("../public/vagueboy.webp", import.meta.url));
const ball_hero_img = readFileSync(new URL("../public/ball-hero.webp", import.meta.url));
const ball_sq_img = readFileSync(new URL("../public/ball-cut.webp", import.meta.url));
const case_closed = readFileSync(new URL("../public/case-closed.webp", import.meta.url));
const case_ajar = readFileSync(new URL("../public/case-ajar.webp", import.meta.url));
const case_open = readFileSync(new URL("../public/case-open.webp", import.meta.url));
const card = readFileSync(new URL("../public/card.jpg", import.meta.url));

const readJson = (req: IncomingMessage): Promise<Record<string, unknown>> =>
  new Promise((resolve, reject) => {
    let body = "";
    req.on("data", (chunk) => {
      body += chunk;
      if (body.length > 10_000) reject(new Error("too large"));
    });
    req.on("end", () => {
      try {
        const parsed = body ? (JSON.parse(body) as unknown) : {};
        resolve(typeof parsed === "object" && parsed !== null && !Array.isArray(parsed) ? (parsed as Record<string, unknown>) : {});
      } catch {
        reject(new Error("bad json"));
      }
    });
  });

/** A whole number of millionths, within what a game can hold (ten million play USDC): the engine answers a
 *  far larger size with numbers too long to read back safely. */
const MOST = 10_000_000 * 1_000_000;
const whole = (v: unknown, allowNegative = false): number | undefined =>
  typeof v === "number" && Number.isSafeInteger(v) && Math.abs(v) <= MOST && (allowNegative || v >= 0) ? v : undefined;
const text = (v: unknown): string => (typeof v === "string" ? v : "");

/** Sign-up is a name and nothing else, so it is limited per address: 5 an hour. Behind a proxy the address is
 *  the first one in x-forwarded-for. */
const SIGNUPS_PER_HOUR = 5;
/** And overall, whatever address they claim to come from: the address behind a proxy is whatever the caller
 *  says it is, so the per-address limit alone does not stop a script. */
export const SIGNUPS_PER_HOUR_OVERALL = 200;
/** What one player may send in a minute. Every change is a line in the saved game, so a script in a loop would
 *  bloat it without this; a person tapping buttons never comes near. Price previews are cheaper and get more. */
export const CHANGES_PER_MINUTE = 40, PREVIEWS_PER_MINUTE = 300;
/** Counts per key over the last minute. */
function limiter() {
  const seen = new Map<string, number[]>();
  return (key: string, max: number, now = Date.now()): boolean => {
    const recent = (seen.get(key) ?? []).filter((t) => t > now - 60_000);
    if (recent.length >= max) { seen.set(key, recent); return false; }
    recent.push(now);
    seen.set(key, recent);
    if (seen.size > 20_000) seen.clear();
    return true;
  };
}

export function serve(game: PerpGame, clock: () => number, adminKey?: string, traffic?: Traffic): Server {
  const signups = new Map<string, number[]>();
  const allow = limiter();
  const cards = new Map<string, { words: string; picture: Buffer }>();
  return createServer(async (req, res) => {
    const zipped = /\bgzip\b/.test(String(req.headers["accept-encoding"] ?? ""));
    const send = (status: number, body: unknown) => {
      const text = JSON.stringify(body);
      // The page asks for the state every few seconds; zipped it is about a fifth of the size.
      if (zipped && text.length > 2000) {
        res.writeHead(status, { "content-type": "application/json", "cache-control": "no-store", "content-encoding": "gzip", vary: "accept-encoding" });
        return res.end(gzipSync(text, { level: 4 }));
      }
      res.writeHead(status, { "content-type": "application/json", "cache-control": "no-store" });
      res.end(text);
    };
    const done = (r: Result) => send(r.ok ? 200 : 400, r);
    try {
      const url = new URL(req.url ?? "/", "http://localhost");
      const token = req.headers.authorization?.replace(/^Bearer /, "");
      const player = game.playerOf(token);
      // HEAD is answered like GET (Node leaves the body out): link checkers ask that way first.
      const method = req.method === "HEAD" ? "GET" : req.method;
      const route = `${method} ${url.pathname}`;
      const isAdmin = adminKey !== undefined && adminKey !== "" && token === adminKey;
      const from = String(req.headers["x-forwarded-for"] ?? "").split(",")[0].trim() || req.socket.remoteAddress || "?";

      if (route === "GET /card.jpg") {
        res.writeHead(200, { "content-type": "image/jpeg", "cache-control": "public, max-age=86400" });
        return res.end(card);
      }
      if (route === "GET /ball-hero.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(ball_hero_img);
      }
      if (route === "GET /ball-cut.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(ball_sq_img);
      }
      if (route === "GET /case-closed.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(case_closed);
      }
      if (route === "GET /case-ajar.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(case_ajar);
      }
      if (route === "GET /case-open.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(case_open);
      }
      if (route === "GET /vagueboy.webp") {
        res.writeHead(200, { "content-type": "image/webp", "cache-control": "public, max-age=86400" });
        return res.end(picture);
      }
      // A market's own address, /m/TICKER: the same page, with a link preview about that market, and its card.
      // /m/TICKER/ball/N is the same market with the ball's answer number N as its preview and card.
      const shared = method === "GET" ? /^\/M\/([A-Z0-9_-]{1,24})(?:\/BALL\/(\d{1,3}))?(\.PNG)?$/.exec(url.pathname.toUpperCase()) : null;
      const sharedMarket = shared ? game.share(shared[1]) : undefined;
      const answer = shared?.[2] === undefined ? undefined : ballAnswers()[Number(shared[2])];
      if (shared?.[3] && shared[2] !== undefined) {
        if (!sharedMarket || !answer) return send(404, { ok: false, error: "No such answer." });
        const slot = `ball ${sharedMarket.ticker} ${Number(shared[2])}`;
        let png = cards.get(slot);
        if (!png) { png = { words: slot, picture: ballCard({ ticker: sharedMarket.ticker, word: answer[0], says: answer[1] }) }; cards.set(slot, png); if (cards.size > 200) cards.delete(cards.keys().next().value!); }
        res.writeHead(200, { "content-type": "image/png", "cache-control": "public, max-age=3600" });
        return res.end(png.picture);
      }
      if (shared?.[3]) {
        if (!sharedMarket) return send(404, { ok: false, error: "No such market." });
        const words = JSON.stringify(sharedMarket);
        let png = cards.get(sharedMarket.ticker);
        if (!png || png.words !== words) { png = { words, picture: marketCard(sharedMarket) }; cards.set(sharedMarket.ticker, png); if (cards.size > 200) cards.delete(cards.keys().next().value!); }
        res.writeHead(200, { "content-type": "image/png", "cache-control": "public, max-age=3600" });
        return res.end(png.picture);
      }
      // A finished season's address, /s/N: the page, with the results as its preview, and the results card.
      const ended = method === "GET" ? /^\/s\/(\d{1,6})(\.png)?$/.exec(url.pathname.toLowerCase()) : null;
      const results = ended ? game.seasonResults(Number(ended[1])) : undefined;
      if (ended?.[2]) {
        if (!results) return send(404, { ok: false, error: "No such season, or it is not over." });
        const words = JSON.stringify(results), slot = `season ${results.season}`;
        let png = cards.get(slot);
        if (!png || png.words !== words) { png = { words, picture: seasonCard(results) }; cards.set(slot, png); }
        res.writeHead(200, { "content-type": "image/png", "cache-control": "public, max-age=3600" });
        return res.end(png.picture);
      }
      if (route === "GET /" || route === "GET /index.html" || shared || ended) {
        // The link-preview card needs a full address; take it from the request, letters and dots only.
        const host = /^[A-Za-z0-9.:-]{1,100}$/.test(req.headers.host ?? "") ? req.headers.host : "";
        const origin = host ? `${req.headers["x-forwarded-proto"] === "http" || host.startsWith("localhost") ? "http" : "https"}://${host}` : "";
        let html = page().toString("utf8");
        if (sharedMarket) {
          const esc = (t: string) => t.replace(/[&<>"]/g, (ch) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[ch]!);
          const title = `${sharedMarket.ticker}-USDC: real, or a nothing burger?`, about = `${sharedMarket.text ? `\u201c${sharedMarket.text.replace(/^[\u2026.\s]+/, "")}\u201d ` : ""}Real if: ${sharedMarket.realIf} Long or short on it. Play money.`;
          html = html
            .replace(/<meta property="og:title" content="[^"]*">/, `<meta property="og:title" content="${esc(title)}">`)
            .replace(/<meta property="og:description" content="[^"]*">/, `<meta property="og:description" content="${esc(about)}">`)
            .replace(/<meta property="og:image" content="[^"]*">/, `<meta property="og:image" content="__ORIGIN__/m/${sharedMarket.ticker}.png">\n<meta property="og:url" content="__ORIGIN__/m/${sharedMarket.ticker}">`);
          if (answer) {
            const said = /[A-Z]/.test(answer[1]) ? `\u201c${answer[1]}\u201d` : "It just looked at me.";
            html = html
              .replace(/<meta property="og:title" content="[^"]*">/, `<meta property="og:title" content="${esc(`I asked the ball about ${sharedMarket.ticker}-USDC. ${said}`)}">`)
              .replace(`__ORIGIN__/m/${sharedMarket.ticker}.png`, `__ORIGIN__/m/${sharedMarket.ticker}/ball/${Number(shared![2])}.png`)
              .replace(`content="__ORIGIN__/m/${sharedMarket.ticker}">`, `content="__ORIGIN__/m/${sharedMarket.ticker}/ball/${Number(shared![2])}">`);
          }
        }
        if (results) {
          const esc = (t: string) => t.replace(/[&<>"]/g, (ch) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[ch]!);
          const amount = (w: unknown) => Math.round(Number(w) / 1_000_000).toLocaleString("en-US");
          const title = results.podium[0] ? `Season ${results.season} of S\u{1F440}N: ${results.podium[0].name} won` : `Season ${results.season} of S\u{1F440}N is over`;
          const about = `${results.podium.map((p, i) => `${i + 1}. ${p.name} ${amount(p.worth)}`).join("  ")}. ${results.rumors} rumors, ${results.real} came true. The next season is open. Play money.`;
          html = html
            .replace(/<meta property="og:title" content="[^"]*">/, `<meta property="og:title" content="${esc(title)}">`)
            .replace(/<meta property="og:description" content="[^"]*">/, `<meta property="og:description" content="${esc(about)}">`)
            .replace(/<meta property="og:image" content="[^"]*">/, `<meta property="og:image" content="__ORIGIN__/s/${results.season}.png">\n<meta property="og:url" content="__ORIGIN__/s/${results.season}">`);
        }
        html = html.replaceAll("__ORIGIN__", origin);
        if (req.method === "GET") traffic?.open(from, req.headers.referer, req.headers["user-agent"], host);
        res.writeHead(200, {
          "content-type": "text/html; charset=utf-8",
          "cache-control": "no-store",
          ...(zipped ? { "content-encoding": "gzip", vary: "accept-encoding" } : {}),
          "content-security-policy": "default-src 'self'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src https://fonts.gstatic.com; script-src 'self' 'unsafe-inline'; img-src 'self' data:; frame-src https://platform.twitter.com",
        });
        return res.end(zipped ? gzipSync(html, { level: 4 }) : html);
      }
      if (route === "GET /api/state") return send(200, await game.view(clock(), player));
      if (route === "POST /api/signup") {
        const recent = (signups.get(from) ?? []).filter((t) => t > Date.now() - 3_600_000);
        if (recent.length >= SIGNUPS_PER_HOUR) return send(429, { ok: false, error: "Too many sign-ups from here. Try again in an hour." });
        const lately = (signups.get("*") ?? []).filter((t) => t > Date.now() - 3_600_000);
        if (lately.length >= SIGNUPS_PER_HOUR_OVERALL) return send(429, { ok: false, error: "A lot of people are signing up right now. Try again in a few minutes." });
        const r = await game.signup(text((await readJson(req)).name));
        if (r.ok) signups.set(from, [...recent, Date.now()]);
        if (r.ok) signups.set("*", [...lately, Date.now()]);
        if (r.ok) traffic?.signup();
        if (signups.size > 5000) signups.clear();
        return done(r);
      }

      if (url.pathname.startsWith("/api/admin/")) {
        if (!isAdmin) return send(403, { ok: false, error: "Admins only." });
        if (route === "GET /api/admin/queue") return send(200, game.queue(clock()));
        if (route === "GET /api/admin/traffic") return send(200, traffic ? traffic.view() : { days: [] });
        if (req.method !== "POST") return send(404, { ok: false, error: "Not found." });
        const b = await readJson(req);
        const terms = { realIf: text(b.real_if), half: Number(b.half), opening: b.opening === undefined || b.opening === null || b.opening === "" ? undefined : Number(b.opening) };
        if (route === "POST /api/admin/post") return done(await game.addByModerator({ link: text(b.link), text: text(b.text), ...terms }, clock()));
        if (route === "POST /api/admin/rekey") return done(await game.rekey(text(b.name)));
        if (route === "POST /api/admin/rename") return done(await game.rename(text(b.name), text(b.to)));
        if (route === "POST /api/admin/random-bets") return done(await game.randomBets(text(b.name), Number(b.count), clock()));
        if (route === "POST /api/admin/reset") return done(await game.reset(clock()));
        if (route === "POST /api/admin/block") return done(await game.block(text(b.author)));
        const id = whole(b.id), market = whole(b.market);
        if (route === "POST /api/admin/approve") return id === undefined ? send(400, { ok: false, error: "Which post?" }) : done(await game.approve(id, terms, clock(), text(b.text)));
        if (route === "POST /api/admin/reject") return id === undefined ? send(400, { ok: false, error: "Which post?" }) : done(await game.reject(id, clock()));
        if (market === undefined) return send(400, { ok: false, error: "Which market?" });
        if (route === "POST /api/admin/rule") return done(await game.rule(market, text(b.evidence), clock()));
        if (route === "POST /api/admin/remove") return done(await game.remove(market, clock()));
        if (route === "POST /api/admin/not-real") return done(await game.notReal(market, clock()));
        return send(404, { ok: false, error: "Not found." });
      }

      if (req.method !== "POST") return send(404, { ok: false, error: "Not found." });
      // What the page reports for the moderator's counts. Anyone may send it; it changes nothing in the game.
      if (route === "POST /api/tap") return send(200, { ok: traffic?.tap(from, text((await readJson(req)).what)) === true });
      if (player === undefined) return send(401, { ok: false, error: "Sign up first." });
      const preview = route === "POST /api/quote";
      if (!allow(`${preview ? "q" : "c"}${player}`, preview ? PREVIEWS_PER_MINUTE : CHANGES_PER_MINUTE)) return send(429, { ok: false, error: "Slow down: too many moves in a minute. Try again shortly." });
      const body = await readJson(req);
      if (route === "POST /api/post") return done(await game.submit(player, { link: text(body.link), text: text(body.text), bigAccount: body.big === true, suggest: text(body.suggest) }, clock()));
      const market = whole(body.market);
      if (market === undefined) return send(400, { ok: false, error: "Which market?" });
      if (route === "POST /api/fund" || route === "POST /api/defund") {
        const amount = whole(body.amount);
        if (amount === undefined || amount === 0) return send(400, { ok: false, error: "Amount must be a positive whole number of millionths." });
        return done(await (route.endsWith("/fund") ? game.fund(player, market, amount, clock()) : game.defund(player, market, amount, clock())));
      }
      if (route === "POST /api/call") return done(await game.call(player, market, text(body.evidence), clock()));
      if (route === "POST /api/dispute") return done(await game.dispute(player, market, text(body.link), clock()));
      if (route === "POST /api/cashout") return done(await game.cashOut(player, market, clock()));
      if (route === "POST /api/trade" || route === "POST /api/quote") {
        // A size is in millionths of a contract and gets multiplied by a price, so it is capped lower than an amount.
        const size = Math.abs(Number(body.size)) <= 1_000_000 * 1_000_000 ? whole(body.size, true) : undefined;
        if (size === undefined || size === 0) return send(400, { ok: false, error: "Size must be a nonzero whole number of millionths." });
        if (route.endsWith("/quote")) return done(await game.quote(market, size, clock(), player, whole(body.amount) ?? 0));
        const traded = await game.trade(player, market, size, clock());
        if (traded.ok) traffic?.trade(player);
        return done(traded);
      }
      return send(404, { ok: false, error: "Not found." });
    } catch (e) {
      // What the caller sent wrong is theirs (400); anything else is ours (500), and its details stay in the log.
      const mine = e instanceof Error && (e.message === "bad json" || e.message === "too large");
      // The engine answered an absurd size with numbers too long to read back: nothing happened, and it is a refusal.
      const absurd = e instanceof Error && /too large to parse safely/.test(e.message) && /\/api\/(quote|trade|fund|defund)$/.test(req.url ?? "");
      if (absurd) return send(400, { ok: false, error: "That is more than the game can hold. Try a smaller amount." });
      if (!mine) console.error("request failed:", req.method, req.url?.split("?")[0], e instanceof Error ? e.message : e);
      send(mine ? 400 : 500, { ok: false, error: mine ? "That request could not be read." : "Something went wrong on our side. Try again." });
    }
  });
}
