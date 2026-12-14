// The only door to the game's numbers: the soon-engine process (see docs/engine-protocol.md).
// One JSON command per line in, one JSON reply per line out, strictly in order.
import { spawn } from "node:child_process";
import type { ChildProcessWithoutNullStreams } from "node:child_process";
import { fileURLToPath } from "node:url";

export type Reply = { ok: boolean; error?: string; conserved?: boolean; [key: string]: unknown };
export type Command = { cmd: string; [key: string]: unknown };

/** Where `lake build soon-engine` puts the binary. On Windows it is `soon-engine.exe`, and a file URL's
 *  `pathname` (`/D:/...`) is not a path there, so the URL is converted properly. */
export function defaultBinary(): string {
  const name = process.platform === "win32" ? "soon-engine.exe" : "soon-engine";
  return fileURLToPath(new URL(`../../.lake/build/bin/${name}`, import.meta.url));
}

export class Engine {
  private proc: ChildProcessWithoutNullStreams;
  private buffer = "";
  private waiting: Array<(line: string) => void> = [];
  private queue: Promise<unknown> = Promise.resolve();

  constructor(binary: string) {
    this.proc = spawn(binary, [], { stdio: ["pipe", "pipe", "pipe"] });
    this.proc.stdout.setEncoding("utf8");
    this.proc.stdout.on("data", (chunk: string) => {
      this.buffer += chunk;
      let end: number;
      while ((end = this.buffer.indexOf("\n")) >= 0) {
        const line = this.buffer.slice(0, end);
        this.buffer = this.buffer.slice(end + 1);
        this.waiting.shift()?.(line);
      }
    });
    // Without this handler a missing binary crashes the server with a bare ENOENT.
    this.proc.on("error", (e) => {
      console.error(`cannot start soon-engine at ${binary}: ${e.message}`);
      console.error("build it first, from the repository root: lake build soon-engine");
      process.exit(1);
    });
    this.proc.on("exit", (code) => {
      if (code !== 0 && code !== null) console.error(`soon-engine exited with code ${code}`);
    });
  }

  /** Send one command and wait for its reply. Commands never overlap. */
  send(command: Command): Promise<Reply> {
    const run = this.queue.then(
      () =>
        new Promise<Reply>((resolve, reject) => {
          this.waiting.push((line) => {
            try {
              // Replies carry integers only. Past 2^53 a plain parse would silently round them.
              if (/\d{16,}/.test(line)) throw new Error("engine reply has a number too large to parse safely");
              const reply = JSON.parse(line) as Reply;
              if (reply.conserved === false) throw new Error("engine reports conserved=false: play money is unaccounted for");
              resolve(reply);
            } catch (e) {
              reject(e);
            }
          });
          this.proc.stdin.write(JSON.stringify(command) + "\n");
        }),
    );
    this.queue = run.catch(() => undefined);
    return run;
  }

  stop(): void {
    this.proc.stdin.end();
  }
}
