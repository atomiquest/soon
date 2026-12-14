// Where posts come from. The game asks a source two things: "what is behind this link?" and "what are this
// post's counters now?". The test posts are one source; X will be another (issue L5).
import { countersAt, fixtures } from "./fixtures.ts";
import type { Counters } from "./fixtures.ts";
import type { Verdict } from "./judge.ts";

export type Post = {
  id: string;
  /** Short name for the market, shown as $SOON-<TICKER>. */
  ticker: string;
  label: string;
  /** Where the engagement numbers come from, shown to players. */
  data: string;
  author: { id: string; handle: string; followers: number };
  /** Seconds since the post was published, at lookup time. */
  ageSeconds: number;
  isReply: boolean;
  text: string;
};

export interface PostSource {
  name: string;
  /** The post behind a link, or undefined if this source does not know the link. */
  lookup(link: string): Promise<Post | undefined>;
  /** The post's counters `secondsSinceOpen` after its market opened, or undefined if they cannot be read now. */
  counters(postId: string, secondsSinceOpen: number): Promise<Counters | undefined>;
  /** A fixed verdict, for sources that do not need the judge. */
  verdictFor?(postId: string): Verdict | undefined;
  /** Posts to offer in the app, for sources that have a fixed set. */
  list?(): Array<{ link: string; label: string; data: string }>;
}

/** A test post is treated as published 30 minutes before it is submitted, as a real one would be. */
const TEST_POST_AGE = 1800;

/** The made-up test posts in fixtures.ts. Links look like `test:slow-burn`. */
export const testPosts: PostSource = {
  name: "test",
  async lookup(link) {
    const f = fixtures.find((x) => `test:${x.id}` === link);
    if (!f) return undefined;
    return {
      id: f.id,
      ticker: f.id.toUpperCase(),
      label: f.label,
      data: f.source,
      author: { id: "test", handle: "test", followers: 1_000_000 },
      ageSeconds: TEST_POST_AGE,
      isReply: false,
      text: "",
    };
  },
  async counters(postId, secondsSinceOpen) {
    const f = fixtures.find((x) => x.id === postId);
    return f ? countersAt(f, secondsSinceOpen + TEST_POST_AGE) : undefined;
  },
  verdictFor(postId) {
    return fixtures.find((x) => x.id === postId)?.verdict;
  },
  list() {
    return fixtures.map((f) => ({ link: `test:${f.id}`, label: f.label, data: f.source }));
  },
};
