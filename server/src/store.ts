// Keeping the saved game somewhere that survives a restart.
//
// The game is one file, events.jsonl. On a host with no lasting disk (most free ones: the files are gone
// whenever the service sleeps, restarts or redeploys) that file is copied to a private GitHub repository
// after every change and fetched from there at start. Set both to turn it on:
//   SOON_STORE_REPO   owner/name of a private repository used only for this (not the code repository)
//   SOON_STORE_TOKEN  a fine-grained token with Contents read and write on that one repository
// One running server per repository: two would overwrite each other.
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";

export type Store = { load(): Promise<string | undefined>; save(text: string): Promise<void> };
type Fetch = (url: string, init?: { method?: string; headers?: Record<string, string>; body?: string; signal?: AbortSignal }) => Promise<{ ok: boolean; status: number; json(): Promise<unknown>; text(): Promise<string> }>;

export function githubStore(repo: string, token: string, path = "events.jsonl", fetchFn: Fetch = fetch as unknown as Fetch): Store {
  if (!/^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(repo)) throw new Error("SOON_STORE_REPO must look like owner/name.");
  const url = `https://api.github.com/repos/${repo}/contents/${path}`;
  const headers = (accept: string) => ({ authorization: `Bearer ${token}`, accept, "x-github-api-version": "2022-11-28", "user-agent": "soon-lite", "content-type": "application/json" });
  let sha: string | undefined;
  const call = (init: { method?: string; accept?: string; body?: string } = {}) =>
    fetchFn(url, { method: init.method ?? "GET", headers: headers(init.accept ?? "application/vnd.github+json"), body: init.body, signal: AbortSignal.timeout(20_000) });

  const head = async (): Promise<boolean> => {
    const res = await call();
    if (res.status === 404) {
      sha = undefined;
      return false;
    }
    if (!res.ok) throw new Error(`the saved game could not be read (GitHub answered ${res.status})`);
    sha = ((await res.json()) as { sha?: string }).sha;
    if (typeof sha !== "string") throw new Error("the saved game could not be read (no file there)");
    return true;
  };

  return {
    /** The saved game, or undefined if there is none yet. Any other failure throws: never start empty by mistake. */
    async load() {
      if (!(await head())) return undefined;
      const raw = await call({ accept: "application/vnd.github.raw+json" });
      if (!raw.ok) throw new Error(`the saved game could not be read (GitHub answered ${raw.status})`);
      return raw.text();
    },
    async save(text) {
      for (let attempt = 0; attempt < 2; attempt++) {
        const res = await call({ method: "PUT", body: JSON.stringify({ message: "save", content: Buffer.from(text, "utf8").toString("base64"), ...(sha ? { sha } : {}) }) });
        if (res.ok) {
          sha = ((await res.json()) as { content?: { sha?: string } }).content?.sha;
          return;
        }
        // 409 or 422: our idea of the file's version is stale. Read it again and retry once.
        if ((res.status === 409 || res.status === 422) && attempt === 0) {
          await head();
          continue;
        }
        throw new Error(`the game could not be saved (GitHub answered ${res.status})`);
      }
    },
  };
}

export function storeFromEnv(env: Record<string, string | undefined> = process.env): Store | undefined {
  const repo = env.SOON_STORE_REPO, token = env.SOON_STORE_TOKEN;
  if (!repo && !token) return undefined;
  if (!repo || !token) throw new Error("Set both SOON_STORE_REPO and SOON_STORE_TOKEN, or neither.");
  return githubStore(repo, token);
}

/** At start: if this machine has no saved game, fetch the stored one. */
export async function restore(store: Store, file: string): Promise<"local" | "fetched" | "new"> {
  if (existsSync(file)) return "local";
  const text = await store.load();
  if (text === undefined) return "new";
  mkdirSync(dirname(file), { recursive: true });
  writeFileSync(file, text);
  return "fetched";
}

/**
 * Copy the file to the store a moment after each change. One save at a time; a change during a save leads to
 * one more save. A failed save is retried later, and the next change retries it sooner.
 */
export function keepSaved(store: Store, file: string, delayMs = 3000, retryMs = 30_000, warn: (m: string) => void = console.warn) {
  let dirty = false, timer: ReturnType<typeof setTimeout> | undefined, running: Promise<void> | undefined;
  const run = async (): Promise<void> => {
    while (dirty) {
      dirty = false;
      try {
        await store.save(readFileSync(file, "utf8"));
      } catch (e) {
        dirty = true;
        warn(`${e instanceof Error ? e.message : e}; will try again`);
        schedule(retryMs);
        return;
      }
    }
  };
  const start = (): Promise<void> => (running ??= run().finally(() => (running = undefined)));
  let dueAt = Infinity;
  const schedule = (ms: number) => {
    clearTimeout(timer);
    dueAt = Date.now() + ms;
    timer = setTimeout(() => {
      dueAt = Infinity;
      void start();
    }, ms);
    timer.unref?.();
  };
  return {
    /** Something changed. `lazy` changes (a timer tick nobody would notice) may wait up to `lazyMs`; they never
     *  push back a save that is already due sooner. */
    changed(lazy = false, lazyMs = 600_000) {
      dirty = true;
      const wait = lazy ? lazyMs : delayMs;
      if (Date.now() + wait < dueAt) schedule(wait);
    },
    /** Save now and wait for it: used when the host is about to stop the server. */
    async flush(): Promise<boolean> {
      await running;
      // A save that fails here is tried again at once, three times in all: there is no "later" when stopping.
      for (let attempt = 0; attempt < 3 && dirty; attempt++) await start();
      clearTimeout(timer);
      dueAt = Infinity;
      return !dirty;
    },
  };
}
