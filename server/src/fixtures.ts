// Fake posts for playing without X access. Counters only: no post text, no author names.
// "observed" totals are lifetime counts read off screenshots of real posts on 2026-12-14;
// every curve, every quote count and everything marked "invented" is made up.
// This file produces fake engagement data. It is not money and never touches a price.

export type Counters = { replies: number; reposts: number; quotes: number };

export type Fixture = {
  id: string;
  label: string;
  source: "observed totals, invented curve" | "invented";
  /** What the stand-in judge says about it (the real judge is issue L6). */
  verdict: { qualifies: boolean; vagueness: number; off_limits: string[]; reason: string };
  final: Counters;
  /** Fraction of the final counters reached after `hours`. */
  curve: (hours: number) => number;
};

const decay = (half: number) => (hours: number) => 1 - Math.pow(0.5, hours / half);

export const fixtures: Fixture[] = [
  {
    id: "slow-burn",
    label: "Slow burn: a steady rise that fades",
    source: "observed totals, invented curve",
    verdict: { qualifies: true, vagueness: 92, off_limits: [], reason: "" },
    final: { replies: 279, reposts: 72, quotes: 40 },
    curve: decay(6),
  },
  {
    id: "punchline",
    label: "Punchline: burns fast, done early",
    source: "observed totals, invented curve",
    verdict: { qualifies: true, vagueness: 81, off_limits: [], reason: "" },
    final: { replies: 113, reposts: 33, quotes: 15 },
    curve: decay(3),
  },
  {
    id: "flat",
    label: "Flat: nobody reacts",
    source: "observed totals, invented curve",
    verdict: { qualifies: true, vagueness: 64, off_limits: [], reason: "" },
    final: { replies: 0, reposts: 0, quotes: 0 },
    curve: () => 0,
  },
  {
    id: "second-wind",
    label: "Second wind: dies, then comes back",
    source: "invented",
    verdict: { qualifies: true, vagueness: 88, off_limits: [], reason: "" },
    final: { replies: 400, reposts: 120, quotes: 60 },
    curve: (h) => (h <= 10 ? 0.4 * decay(2.5)(h) / decay(2.5)(10) : h <= 20 ? 0.4 : 0.4 + 0.6 * decay(4)(h - 20)),
  },
  {
    id: "spike",
    label: "Spike: a wall of replies in one hour",
    source: "invented",
    verdict: { qualifies: true, vagueness: 70, off_limits: [], reason: "" },
    final: { replies: 3000, reposts: 50, quotes: 5 },
    curve: (h) => (h <= 2 ? 0.01 * (h / 2) : h <= 3 ? 0.01 + 0.97 * (h - 2) : 0.98 + 0.02 * decay(6)(h - 3)),
  },
  {
    id: "announcement",
    label: "Announcement: says exactly what is launching",
    source: "invented",
    verdict: { qualifies: false, vagueness: 8, off_limits: [], reason: "A plain announcement with the facts in it is not a rumor or a vague post." },
    final: { replies: 500, reposts: 200, quotes: 80 },
    curve: decay(4),
  },
];

/** The fake post's counters `seconds` after it was submitted. */
export function countersAt(fixture: Fixture, seconds: number): Counters {
  const f = Math.min(1, Math.max(0, fixture.curve(seconds / 3600)));
  return {
    replies: Math.floor(fixture.final.replies * f),
    reposts: Math.floor(fixture.final.reposts * f),
    quotes: Math.floor(fixture.final.quotes * f),
  };
}
