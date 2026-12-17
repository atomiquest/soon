// The only door to the game's numbers: the soon-perp process (see docs/perp-protocol.md).
// One JSON command per line in, one JSON reply per line out, strictly in order.
import { spawn } from "node:child_process";
import type { ChildProcessWithoutNullStreams } from "node:child_process";

export type Reply = { ok: boolean; error?: string; conserved?: boolean; [key: string]: unknown };
export type Command = { cmd: string; [key: string]: unknown };

/**
 * Read one reply line exactly. The engine's numbers are whole and can be of any size (Lean's `Nat` and `Int`);
 * JavaScript's own numbers are exact only up to 2^53, about 9.0e15, which in millionths is 9 billion play
 * USDC. So a whole number of 16 digits or more is read as a string of its digits, unchanged, and every
 * smaller one as a number. Nothing here does arithmetic: the server passes engine values through.
 */
export function parseReply(line: string): Reply {
  let out = "", i = 0;
  const n = line.length;
  while (i < n) {
    const c = line[i]!;
    if (c === '"') {
      // A string: copy it whole, minding escapes, so digits inside it are left alone.
      let j = i + 1;
      while (j < n && line[j] !== '"') j += line[j] === "\\" ? 2 : 1;
      out += line.slice(i, j + 1);
      i = j + 1;
    } else if (c === "-" || (c >= "0" && c <= "9")) {
      let j = i + 1;
      while (j < n && line[j]! >= "0" && line[j]! <= "9") j++;
      const token = line.slice(i, j);
      // Only whole numbers are widened. A fraction or an exponent (the engine writes neither) stays as it is.
      const whole = j >= n || (line[j] !== "." && line[j] !== "e" && line[j] !== "E");
      out += whole && token.replace("-", "").length >= 16 ? `"${token}"` : token;
      i = j;
    } else {
      out += c;
      i++;
    }
  }
  return JSON.parse(out) as Reply;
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
      console.error(`cannot start soon-perp at ${binary}: ${e.message}`);
      console.error("build it first, from the repository root: lake build soon-perp");
      process.exit(1);
    });
    this.proc.on("exit", (code) => {
      if (code !== 0 && code !== null) console.error(`soon-perp exited with code ${code}`);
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
              const reply = parseReply(line);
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
