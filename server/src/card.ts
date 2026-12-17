// A market's share card: the picture shown when its link is posted on X or in a chat (1200x630 PNG).
//
// No dependencies, so the letters are not drawn from a font file: `public/card-glyphs.png` is a grey sheet of
// our typeface's letters at the four sizes the card uses, `card-glyphs.json` says where each one is, and
// `public/card-base.png` is the fixed part of the card. This file reads the two pictures, copies letters onto
// the base, and writes a PNG. `scripts/card-assets/make.py` makes the three files.
//
// The card carries no price: X keeps a card for days, and a stale price would mislead.
import { readFileSync } from "node:fs";
import { deflateSync, inflateSync, crc32 } from "node:zlib";

type Picture = { width: number; height: number; channels: number; data: Buffer };
type Glyph = [x: number, y: number, w: number, h: number, dx: number, dy: number, advance: number];
type Face = { size: number; ascent: number; line: number; glyphs: Record<string, Glyph> };

/** Read an 8-bit grey or RGB PNG that is not interlaced (what `make.py` writes). */
export function readPng(file: Buffer): Picture {
  if (file.readUInt32BE(0) !== 0x89504e47) throw new Error("not a PNG");
  let at = 8, width = 0, height = 0, channels = 0;
  const parts: Buffer[] = [];
  while (at < file.length) {
    const size = file.readUInt32BE(at), kind = file.toString("latin1", at + 4, at + 8), body = file.subarray(at + 8, at + 8 + size);
    if (kind === "IHDR") {
      width = body.readUInt32BE(0);
      height = body.readUInt32BE(4);
      const colour = body[9];
      if (body[8] !== 8 || (colour !== 0 && colour !== 2) || body[12] !== 0) throw new Error("only 8-bit grey or RGB PNGs, not interlaced");
      channels = colour === 0 ? 1 : 3;
    } else if (kind === "IDAT") parts.push(body);
    at += 12 + size;
  }
  const raw = inflateSync(Buffer.concat(parts)), row = width * channels, data = Buffer.alloc(row * height);
  for (let y = 0; y < height; y++) {
    const filter = raw[y * (row + 1)], from = y * (row + 1) + 1, to = y * row;
    for (let i = 0; i < row; i++) {
      const a = i >= channels ? data[to + i - channels] : 0, b = y > 0 ? data[to + i - row] : 0, c = i >= channels && y > 0 ? data[to + i - row - channels] : 0;
      let add = 0;
      if (filter === 1) add = a;
      else if (filter === 2) add = b;
      else if (filter === 3) add = (a + b) >> 1;
      else if (filter === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); add = pa <= pb && pa <= pc ? a : pb <= pc ? b : c; }
      data[to + i] = (raw[from + i] + add) & 255;
    }
  }
  return { width, height, channels, data };
}

/** Write an RGB picture as a PNG. */
export function writePng(p: Picture): Buffer {
  const row = p.width * 3, raw = Buffer.alloc((row + 1) * p.height);
  for (let y = 0; y < p.height; y++) p.data.copy(raw, y * (row + 1) + 1, y * row, (y + 1) * row);
  const chunk = (kind: string, body: Buffer) => {
    const out = Buffer.alloc(12 + body.length);
    out.writeUInt32BE(body.length, 0);
    out.write(kind, 4, "latin1");
    body.copy(out, 8);
    out.writeUInt32BE(crc32(out.subarray(4, 8 + body.length)) >>> 0, 8 + body.length);
    return out;
  };
  const head = Buffer.alloc(13);
  head.writeUInt32BE(p.width, 0);
  head.writeUInt32BE(p.height, 4);
  head.set([8, 2, 0, 0, 0], 8);
  return Buffer.concat([Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]), chunk("IHDR", head), chunk("IDAT", deflateSync(raw, { level: 6 })), chunk("IEND", Buffer.alloc(0))]);
}

const asset = (name: string) => readFileSync(new URL(`../public/${name}`, import.meta.url));
let loaded: { base: Picture; season: Picture; ball: Picture; sheet: Picture; faces: Record<string, Face> } | undefined;
function assets() {
  return (loaded ??= { base: readPng(asset("card-base.png")), season: readPng(asset("card-season.png")), ball: readPng(asset("card-ball.png")), sheet: readPng(asset("card-glyphs.png")), faces: JSON.parse(asset("card-glyphs.json").toString("utf8")) });
}

/** Letters the sheet does not have (emoji, other scripts) are left out; a few common ones are swapped for a near one. */
function known(face: Face, text: string): string {
  const swap: Record<string, string> = { " ": " ", "‐": "-", "‑": "-", "−": "-", "«": "“", "»": "”" };
  let out = "";
  for (const ch of text.normalize("NFKD")) {
    const c = swap[ch] ?? ch;
    if (c in face.glyphs) out += c;
    else if (/\s/.test(c)) out += " ";
  }
  return out.replace(/ {2,}/g, " ").trim();
}
const widthOf = (face: Face, text: string, tight: number) => { let w = 0; for (const ch of text) w += face.glyphs[ch][6] + tight; return w; };

/** Break text into at most `max` lines of `width`; what does not fit ends with an ellipsis. */
export function wrap(face: Face, text: string, width: number, max: number, tight = 0): string[] {
  const lines: string[] = [];
  let line = "";
  const words = text.split(" ").filter(Boolean);
  for (let i = 0; i < words.length; i++) {
    const next = line ? `${line} ${words[i]}` : words[i];
    if (widthOf(face, next, tight) <= width) { line = next; continue; }
    if (lines.length === max - 1) {
      // The last line: cut until the ellipsis fits.
      let cut = line || words[i];
      while (cut && widthOf(face, `${cut}…`, tight) > width) cut = cut.slice(0, -1);
      lines.push(`${cut.trimEnd()}…`);
      return lines;
    }
    if (line) lines.push(line);
    line = words[i];
    while (widthOf(face, line, tight) > width) line = line.slice(0, -1); // one word wider than the line
  }
  if (line) lines.push(line);
  return lines;
}

function draw(to: Picture, sheet: Picture, face: Face, text: string, x: number, top: number, colour: [number, number, number], tight = 0): void {
  let pen = x;
  for (const ch of text) {
    const [gx, gy, w, h, dx, dy, advance] = face.glyphs[ch];
    const left = Math.round(pen) + dx, up = top + dy;
    for (let j = 0; j < h; j++) {
      const y = up + j;
      if (y < 0 || y >= to.height) continue;
      for (let i = 0; i < w; i++) {
        const px = left + i, a = sheet.data[(gy + j) * sheet.width + gx + i];
        if (a === 0 || px < 0 || px >= to.width) continue;
        const o = (y * to.width + px) * 3;
        for (let k = 0; k < 3; k++) to.data[o + k] = (to.data[o + k] * (255 - a) + colour[k] * a + 127) / 255;
      }
    }
    pen += advance + tight;
  }
}
function fill(to: Picture, x: number, y: number, w: number, h: number, colour: [number, number, number]): void {
  for (let j = y; j < y + h; j++) for (let i = x; i < x + w; i++) { const o = (j * to.width + i) * 3; to.data[o] = colour[0]; to.data[o + 1] = colour[1]; to.data[o + 2] = colour[2]; }
}

export interface CardWords { ticker: string; handle: string; text?: string; realIf: string }

/** The card for one market. */
export function marketCard(words: CardWords): Buffer {
  const { base, sheet, faces } = assets();
  const card: Picture = { ...base, data: Buffer.from(base.data) };
  const ink: [number, number, number] = [10, 10, 10], mute: [number, number, number] = [94, 90, 84], line: [number, number, number] = [227, 221, 214];
  const left = 60, width = 730;
  let y = 128;
  const quote = words.text ? known(faces.quote, words.text.replace(/^[….\s]+/, "")) : "";
  if (quote) {
    for (const l of wrap(faces.quote, `“${quote}”`, width, 3, -1.2)) { draw(card, sheet, faces.quote, l, left, y, ink, -1.2); y += faces.quote.line; }
    y += 6;
    draw(card, sheet, faces.small, known(faces.small, `@${words.handle} on X`), left, y, mute);
    y += faces.small.line + 22;
  } else y += 10;
  fill(card, left, y, width, 2, line);
  y += 22;
  draw(card, sheet, faces.small, "REAL IF", left, y, mute, 2.5);
  y += faces.small.line + 4;
  const room = Math.max(1, Math.min(quote ? 3 : 6, Math.floor((498 - y) / faces.rule.line)));
  for (const l of wrap(faces.rule, known(faces.rule, words.realIf), width, room, -0.5)) { draw(card, sheet, faces.rule, l, left, y, ink, -0.5); y += faces.rule.line; }
  // The ticker, top right, shrunk to the small letters when it is long.
  const name = known(faces.ticker, `${words.ticker}-USDC`), big = widthOf(faces.ticker, name, -1.5);
  if (big <= 560) draw(card, sheet, faces.ticker, name, 1140 - big, 40, ink, -1.5);
  else { const small = known(faces.rule, name); draw(card, sheet, faces.rule, small, 1140 - widthOf(faces.rule, small, 0), 50, ink); }
  return writePng(card);
}

export interface BallWords { ticker: string; word: string; says: string }

/** The card for one answer of the ball about one market: the answer in large letters, and the short word in the ball's window. */
export function ballCard(words: BallWords): Buffer {
  const { ball: base, sheet, faces } = assets();
  const card: Picture = { ...base, data: Buffer.from(base.data) };
  const ink: [number, number, number] = [10, 10, 10], mute: [number, number, number] = [94, 90, 84], line: [number, number, number] = [227, 221, 214];
  const left = 60, width = 680;
  let y = 138;
  draw(card, sheet, faces.small, "I ASKED THE BALL ABOUT", left, y, mute, 2.5);
  y += faces.small.line + 2;
  draw(card, sheet, faces.ticker, wrap(faces.ticker, known(faces.ticker, `${words.ticker}-USDC`), width, 1, -1.5)[0], left, y, ink, -1.5);
  y += faces.ticker.line + 14;
  fill(card, left, y, width, 2, line);
  y += 22;
  // An answer with no letters we can draw (the one that is only a pair of eyes): the ball keeps its eyes and the card says so.
  const says = known(faces.shout, words.says), word = known(faces.window, words.word);
  draw(card, sheet, faces.small, says ? "IT SAID" : "IT SAID NOTHING", left, y, mute, 2.5);
  y += faces.small.line + 6;
  for (const l of wrap(faces.shout, says || "IT JUST LOOKED AT ME.", width, 3, -2.6)) { draw(card, sheet, faces.shout, l, left - 3, y, ink, -2.6); y += 70; }
  if (says && word) {
    // The window of the ball in card-ball.png: an ellipse centred here. Cover the eyes, then set the word in the middle.
    const cx = 963.6, cy = 311.2, rx = 93.6, ry = 99.2, glass = [238, 235, 233];
    for (let j = Math.floor(cy - ry); j <= Math.ceil(cy + ry); j++) for (let i = Math.floor(cx - rx); i <= Math.ceil(cx + rx); i++) {
      const d = Math.hypot((i + 0.5 - cx) / rx, (j + 0.5 - cy) / ry), a = Math.max(0, Math.min(1, (1 - d) * rx)); // soft over the last pixel
      if (a === 0) continue;
      const o = (j * card.width + i) * 3;
      for (let k = 0; k < 3; k++) card.data[o + k] = Math.round(card.data[o + k] * (1 - a) + glass[k] * a);
    }
    const rows = wrap(faces.window, word, 150, 3, -0.8), step = 31;
    let top = Math.round(cy - (rows.length * step) / 2 - 3);
    for (const l of rows) { draw(card, sheet, faces.window, l, Math.round(cx - widthOf(faces.window, l, -0.8) / 2), top, ink, -0.8); top += step; }
  }
  return writePng(card);
}

export interface SeasonWords { season: number; podium: Array<{ name?: string; worth: unknown }>; players: number; rumors: number; real: number; burgers: number }
/** Play money in millionths, as "12,345". */
const whole = (worth: unknown) => Math.round(Number(worth) / 1_000_000).toLocaleString("en-US");

/** The card for a finished season: the winner, the next two, and what happened to the rumors. */
export function seasonCard(words: SeasonWords): Buffer {
  const { season: base, sheet, faces } = assets();
  const card: Picture = { ...base, data: Buffer.from(base.data) };
  const ink: [number, number, number] = [10, 10, 10], mute: [number, number, number] = [94, 90, 84], line: [number, number, number] = [227, 221, 214];
  const left = 60, width = 730, right = left + width;
  // A name in letters the sheet lacks cannot be drawn; say so rather than leave a gap.
  const nameOf = (face: Face, name: string | undefined, room: number) => wrap(face, known(face, name ?? "") || "(a name we cannot draw)", room, 1)[0];
  const title = `SEASON ${words.season}`;
  draw(card, sheet, faces.ticker, title, 1140 - widthOf(faces.ticker, title, -1.5), 40, ink, -1.5);
  let y = 128;
  const [first, ...rest] = words.podium;
  if (!first) {
    draw(card, sheet, faces.quote, "Nobody played.", left, y, ink, -1.2);
    return writePng(card);
  }
  draw(card, sheet, faces.small, "WINNER", left, y, mute, 2.5);
  y += faces.small.line + 2;
  draw(card, sheet, faces.quote, nameOf(faces.quote, first.name, width), left, y, ink, -1.2);
  y += faces.quote.line;
  draw(card, sheet, faces.small, `${whole(first.worth)} play USDC, from 10,000`, left, y, mute);
  y += faces.small.line + 22;
  for (const [i, p] of rest.slice(0, 2).entries()) {
    fill(card, left, y, width, 2, line);
    y += 14;
    const amount = whole(p.worth), w = widthOf(faces.rule, amount, 0);
    draw(card, sheet, faces.rule, `${i + 2}.`, left, y, mute);
    draw(card, sheet, faces.rule, nameOf(faces.rule, p.name, width - w - 80), left + 44, y, ink, -0.5);
    draw(card, sheet, faces.rule, amount, right - w, y, ink);
    y += faces.rule.line + 10;
  }
  fill(card, left, y, width, 2, line);
  y += 20;
  const s = (n: number, one: string, many: string) => `${n} ${n === 1 ? one : many}`;
  draw(card, sheet, faces.small, `${s(words.players, "player", "players")} \u00b7 ${s(words.rumors, "rumor", "rumors")} \u00b7 ${words.real} came true \u00b7 ${s(words.burgers, "nothing burger", "nothing burgers")}`, left, y, mute);
  return writePng(card);
}
