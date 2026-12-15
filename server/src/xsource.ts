// Posts from X, through the official API only (no scraping, no browser automation: X's developer rules
// forbid both). One request reads one post: its text, author, age and public counters.
//
// NEVER RUN AGAINST THE REAL API. It is written from X's documentation for GET /2/tweets/{id} and tested
// against responses of the documented shape. The first real run needs a developer account and a bearer token,
// and may show differences; treat it as untested until then.
import type { Counters } from "./fixtures.ts";
import type { Post, PostSource } from "./sources.ts";

type Fetch = (url: string, init: { headers: Record<string, string>; signal?: AbortSignal }) => Promise<{ ok: boolean; status: number; json(): Promise<unknown> }>;

export type XOptions = {
  bearer: string;
  /** Most post reads per day, lookups and readings together. Each one is billed by X. */
  dailyReads?: number;
  fetch?: Fetch;
  /** Real time in milliseconds; for tests. */
  clock?: () => number;
  log?: (message: string) => void;
};

const LINK = /^https?:\/\/(?:www\.|mobile\.)?(?:x|twitter)\.com\/[A-Za-z0-9_]{1,15}\/status\/(\d{5,25})(?:[/?#].*)?$/;
const API = "https://api.x.com/2/tweets/";

type ApiPost = {
  id: string;
  text?: string;
  created_at?: string;
  author_id?: string;
  in_reply_to_user_id?: string;
  referenced_tweets?: Array<{ type: string; id: string }>;
  public_metrics?: { reply_count?: number; retweet_count?: number; quote_count?: number };
};
type ApiReply = { data?: ApiPost; includes?: { users?: Array<{ id: string; username?: string; public_metrics?: { followers_count?: number } }> } };

const whole = (n: unknown): number | undefined => (typeof n === "number" && Number.isSafeInteger(n) && n >= 0 ? n : undefined);

export function xPosts(options: XOptions): PostSource {
  const fetcher = options.fetch ?? (globalThis.fetch as unknown as Fetch);
  const clock = options.clock ?? Date.now;
  const log = options.log ?? ((m) => console.warn(m));
  const limit = options.dailyReads ?? 2000;
  let day = "";
  let used = 0;

  // One billed read. Returns undefined when over budget, on any HTTP error, or on a rate limit.
  async function read(id: string, query: string): Promise<ApiReply | undefined> {
    const today = new Date(clock()).toISOString().slice(0, 10);
    if (today !== day) {
      if (day) log(`X reads on ${day}: ${used} of ${limit}`);
      day = today;
      used = 0;
    }
    if (used >= limit) {
      log(`X read budget for ${day} is used up (${limit}); skipping.`);
      return undefined;
    }
    used += 1;
    try {
      const res = await fetcher(`${API}${id}?${query}`, { headers: { authorization: `Bearer ${options.bearer}` }, signal: AbortSignal.timeout(15_000) });
      if (!res.ok) {
        log(`X returned ${res.status} for post ${id}`);
        return undefined;
      }
      return (await res.json()) as ApiReply;
    } catch (e) {
      log(`X request failed for post ${id}: ${e instanceof Error ? e.message : "error"}`);
      return undefined;
    }
  }

  const counters = (p: ApiPost | undefined): Counters | undefined => {
    const replies = whole(p?.public_metrics?.reply_count), reposts = whole(p?.public_metrics?.retweet_count), quotes = whole(p?.public_metrics?.quote_count);
    return replies === undefined || reposts === undefined || quotes === undefined ? undefined : { replies, reposts, quotes };
  };

  // The counters read with a post at lookup, so opening a market does not pay for a second read.
  const atLookup = new Map<string, Counters>();

  return {
    name: "x",
    async lookup(link): Promise<Post | undefined> {
      const id = LINK.exec(link)?.[1];
      if (!id) return undefined;
      const reply = await read(id, "tweet.fields=created_at,public_metrics,author_id,in_reply_to_user_id,referenced_tweets&expansions=author_id&user.fields=username,public_metrics");
      const p = reply?.data;
      const author = reply?.includes?.users?.find((u) => u.id === p?.author_id);
      const created = p?.created_at ? Date.parse(p.created_at) : NaN;
      const followers = whole(author?.public_metrics?.followers_count);
      const first = counters(p);
      if (!p || p.id !== id || !author?.username || followers === undefined || Number.isNaN(created) || !first) return undefined;
      atLookup.set(id, first);
      return {
        id,
        ticker: author.username.toUpperCase(),
        label: `A post by @${author.username}`,
        data: "X",
        // The numeric id, never the handle: handles change hands.
        author: { id: author.id, handle: author.username, followers },
        ageSeconds: Math.max(0, Math.floor((clock() - created) / 1000)),
        // Replies and plain reposts are not submittable; a quote post is its author's own post.
        isReply: p.in_reply_to_user_id !== undefined || (p.referenced_tweets ?? []).some((r) => r.type === "replied_to" || r.type === "retweeted"),
        text: p.text ?? "",
      };
    },
    async counters(postId, secondsSinceOpen) {
      if (secondsSinceOpen === 0 && atLookup.has(postId)) {
        const first = atLookup.get(postId);
        atLookup.delete(postId);
        return first;
      }
      return counters((await read(postId, "tweet.fields=public_metrics"))?.data);
    },
  };
}

/** The X source, if a bearer token is configured: SOON_X_BEARER, and optionally SOON_X_DAILY_READS. */
export function xFromEnv(env: Record<string, string | undefined> = process.env): PostSource | undefined {
  if (!env.SOON_X_BEARER) return undefined;
  const dailyReads = Number(env.SOON_X_DAILY_READS);
  return xPosts({ bearer: env.SOON_X_BEARER, dailyReads: Number.isSafeInteger(dailyReads) && dailyReads > 0 ? dailyReads : undefined });
}
