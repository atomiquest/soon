// Who came by: daily counts for the moderator's page. No outside tracker and no cookies.
//
// Kept per day (UTC): page opens, rough unique visitors, phones, link-preview robots, where visitors came
// from, sign-ups, players who traded, trades, ball shakes and briefcase opens.
//
// "Unique" needs something to tell two visitors apart. That is a short salted hash of the network address,
// kept for the current day only: at midnight the hashes and the salt are thrown away and only the counts
// stay. No address is ever written down.
import { createHash, randomBytes } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";

export const TAPS = ["ball", "case"] as const;
export type Tap = (typeof TAPS)[number];
type Day = { opens: number; visitors: number; phones: number; robots: number; signups: number; traders: number; trades: number; ball: number; case: number; from: Record<string, number> };
type Saved = { days: Record<string, Day>; today?: { day: string; salt: string; seen: string[]; traded: number[] } };

const KEEP_DAYS = 30, MAX_SEEN = 50_000, MAX_SOURCES = 15, TAPS_PER_HOUR = 120;
const ROBOT = /bot|crawl|spider|preview|facebookexternalhit|slack|discord|whatsapp|curl|wget|python|node|headless|monitor|uptime/i;
const empty = (): Day => ({ opens: 0, visitors: 0, phones: 0, robots: 0, signups: 0, traders: 0, trades: 0, ball: 0, case: 0, from: {} });

/** Where a visitor came from, as a short name. Never a full address: only the site's name. */
export function source(referer: string | undefined, self: string | undefined): string {
  if (!referer) return "direct";
  let host: string;
  try { host = new URL(referer).hostname.toLowerCase().replace(/^www\./, ""); } catch { return "direct"; }
  if (self && host === self.toLowerCase().split(":")[0]) return "direct";
  if (host === "t.co" || host === "x.com" || host.endsWith(".x.com") || host === "twitter.com" || host.endsWith(".twitter.com")) return "X";
  if (host === "t.me" || host.endsWith("telegram.org")) return "Telegram";
  if (host === "github.com" || host.endsWith(".github.com")) return "GitHub";
  if (/(^|\.)google\./.test(host)) return "Google";
  return /^[a-z0-9.-]{1,60}$/.test(host) ? host : "other";
}

export class Traffic {
  private days: Record<string, Day> = {};
  private day = "";
  private salt = "";
  private seen = new Set<string>();
  private traded = new Set<number>();
  private taps = new Map<string, number[]>();
  private file?: string;
  private onChange?: () => void;
  private clock: () => number;

  constructor(file?: string, onChange?: () => void, clock: () => number = Date.now) {
    this.file = file;
    this.onChange = onChange;
    this.clock = clock;
    if (file && existsSync(file)) {
      try {
        const saved = JSON.parse(readFileSync(file, "utf8")) as Saved;
        this.days = saved.days ?? {};
        if (saved.today) {
          this.day = saved.today.day;
          this.salt = saved.today.salt;
          this.seen = new Set(saved.today.seen);
          this.traded = new Set(saved.today.traded);
        }
      } catch {
        // A file that cannot be read is not worth stopping the game for: start counting again.
      }
    }
  }

  private today(): Day {
    const day = new Date(this.clock()).toISOString().slice(0, 10);
    if (day !== this.day) {
      this.day = day;
      this.salt = randomBytes(16).toString("hex");
      this.seen.clear();
      this.traded.clear();
      for (const old of Object.keys(this.days).sort().slice(0, -KEEP_DAYS)) delete this.days[old];
    }
    return (this.days[day] ??= empty());
  }

  private changed(): void {
    if (this.file) {
      mkdirSync(dirname(this.file), { recursive: true });
      const saved: Saved = { days: this.days, today: { day: this.day, salt: this.salt, seen: [...this.seen], traded: [...this.traded] } };
      writeFileSync(this.file, JSON.stringify(saved));
    }
    this.onChange?.();
  }

  private who(address: string): string {
    return createHash("sha256").update(this.salt).update(address).digest("hex").slice(0, 12);
  }

  /** The page was opened. */
  open(address: string, referer: string | undefined, agent: string | undefined, self?: string): void {
    const d = this.today();
    if (!agent || ROBOT.test(agent)) {
      d.robots++;
      return this.changed();
    }
    d.opens++;
    const id = this.who(address);
    if (!this.seen.has(id) && this.seen.size < MAX_SEEN) {
      this.seen.add(id);
      d.visitors++;
      if (/Mobi|Android|iPhone|iPad/i.test(agent)) d.phones++;
      const from = source(referer, self);
      if (from in d.from || Object.keys(d.from).length < MAX_SOURCES) d.from[from] = (d.from[from] ?? 0) + 1;
      else d.from.other = (d.from.other ?? 0) + 1;
    }
    this.changed();
  }

  signup(): void {
    this.today().signups++;
    this.changed();
  }

  trade(player: number): void {
    const d = this.today();
    d.trades++;
    if (!this.traded.has(player)) {
      this.traded.add(player);
      d.traders++;
    }
    this.changed();
  }

  /** Something the page reports: a shake of the ball, a look in the briefcase. Limited per address. */
  tap(address: string, what: string): boolean {
    if (!(TAPS as readonly string[]).includes(what)) return false;
    const now = this.clock(), recent = (this.taps.get(address) ?? []).filter((t) => t > now - 3_600_000);
    if (recent.length >= TAPS_PER_HOUR) return false;
    this.taps.set(address, [...recent, now]);
    if (this.taps.size > 5000) this.taps.clear();
    this.today()[what as Tap]++;
    this.changed();
    return true;
  }

  /** The last days, newest first. */
  view(): { days: Array<Day & { day: string }> } {
    this.today();
    return { days: Object.keys(this.days).sort().reverse().slice(0, 14).map((day) => ({ day, ...this.days[day] })) };
  }
}
