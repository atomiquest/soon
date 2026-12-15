# S👀N: notes for Claude Code

S👀N is a perp market on rumors. A market's price is a rumor's heat index: how loud X is about one vague post.
The engine and rules are written in Lean 4. Read `README.md` first: it says what exists, what each theorem means and what is
not built or not proven.

Status: v0 research code. Not audited. Never describe it as safe for real funds.

## Layout

- `Soon/Engine.lean`: the risk engine, a port of the core of Percolator
  (https://github.com/aeyakovenko/percolator, Rust, Apache-2.0). Pure Lean with proofs. Unbounded `Nat`/`Int` for
  now, so it is a model and does not yet run on chain.
- `Soon/EngineFixed.lean`: the engine on Percolator's widths (u64, u128, i128) with overflow as an error; each
  operation is proven to refine the one in `Soon/Engine.lean`. Not yet compilable by lean-svm (no u64 limbs).
- `Soon/Limbs.lean`: 128-bit arithmetic on two `UInt64` words (pure `@[inline]` functions lean-svm compiles),
  each operation proven against the number it stands for. `LimbsProgram.lean` is a test program that runs them;
  `scripts/limbs-test.sh` compares it with Rust's `u128` in LiteSVM. It is never deployed.
- `Soon/Rumor.lean`, `Soon/RumorProofs.lean`, `Soon/RumorGame.lean`, `SoonPerp.lean`: **the game the site runs**, the
  SOON index perp (`docs/soon-perp.md`): rules of one market, their proofs, the whole game with `Conserved`
  for every operation, and the `soon-perp` binary (`docs/perp-protocol.md`, `scripts/perp-test.sh`). Its server
  is `server/src/perpgame.ts`, `perphttp.ts`, `main.ts` and `server/public/perp.html`.
- `Soon/Heat.lean`: heat market rules (post, confirm ×2, deny ÷5, delist) and leverage caps. Pure Lean with proofs.
- `Soon/Lite.lean`: the rules of S👀N lite (`docs/lite-v1.md`): heat from counters, market lifetime, house quote,
  spotter bonus, season reset. Pure Lean with proofs, on top of the engine.
- `Soon/Game.lean`: the whole lite game: wallets, one engine per market ("table"), funding, liquidation by house
  takeover, closing and paying out, season reset, with `Conserved` proven for every operation.
- `SoonEngine.lean`: the `soon-engine` binary. JSON commands in, JSON replies out; it only calls `Soon/`. Its
  protocol is documented in `docs/engine-protocol.md` and pinned by `tests/engine/` (`scripts/engine-test.sh`).
- `server/`: the lite game server, TypeScript run directly by Node 22.18+ with no dependencies and no build step
  (erasable type syntax only). `engine.ts` is the only door to the binary; `game.ts` holds the rules the engine
  does not know; nothing in `server/` may compute a price, balance, margin or payout.
- `Program.lean`: the on-chain program, compiled to sBPF by lean-svm through lean-solana-kit
  (https://github.com/Lean-Client/lean-solana-kit, pinned in `lakefile.toml`). Today it is the SOON index market and its status
  (`open`, `rule`, `fade`), with no trading.
- `tests/`: LiteSVM tests (Rust) that run the compiled `build/soon.so`.

## Build and check

Needs Lean 4.36.0 (elan reads `lean-toolchain`), Rust 1.97.1+, Node 18+, and a clone of lean-solana-kit with its
`bin/` on `PATH` for `lsk`.

    lake build      # checks every proof; must pass with no `sorry`
    scripts/perp-test.sh     # the scripted SOON index game through the soon-perp binary
    scripts/engine-test.sh   # the scripted heat game through the soon-engine binary
    scripts/limbs-test.sh    # the limb arithmetic, compiled by lean-svm, against Rust's u128
    lsk build       # build/soon.so
    lsk test        # LiteSVM tests
    lsk prove       # axioms of Program.lean's theorems, then the bytecode-matches-source proof

`lsk prove` has not printed `bytecode: PROVEN` for the program as it is now (the SOON index market, 2026-12-15):
it prints `bytecode: NOT PROVEN` after 1 hour 42 minutes and 7.1 GB, with 167 goals open (account reads
across writes to the stack). Say the build is
tested, not proven to match its source, until it does. It is not run automatically: after any change to
`Program.lean`, run it again. Keep `pubkeyEq` (through `requireOwner`, `requireKey`) to at most 4 uses, avoid
`Kit.copyKey` and `Kit.checkedMul64`, and read every account before the clock (`getClock`) in `Program.lean`:
the prover cannot handle more (see the header of `Program.lean`).

## Rules

1. **No change to `Soon/` without its proof.** A new engine operation ships with its `_inv` theorem (it keeps
   `Inv`). No `sorry`, no `axiom`, no `native_decide`. Every theorem must rest only on `propext`,
   `Classical.choice` and `Quot.sound`; check with `#print axioms`.
2. **Port from Percolator, do not invent.** When adding engine behavior, read the matching Rust in Percolator
   first and keep its semantics (rounding direction included). If you deviate, say why in the doc comment.
3. **Weakening a theorem is a design decision, not a fix.** If a proof will not go through, do not loosen the
   statement, add a hypothesis or delete the theorem to get a green build. Stop and report what fails.
4. **Every on-chain instruction gets LiteSVM tests**, including the refusals (wrong signer, wrong owner, settled
   market, overflow).
5. **Keep `README.md` honest.** When something gets built or proven, move it out of "What is not proven or not
   built". When you add something unproven, add it there.
6. **Keep `NOTICE` current** when porting more of Percolator or taking code from the kit.
7. **No real funds, no mainnet, no real keys.** Devnet and LiteSVM only. `keys/` is gitignored; keep it that way.
8. Work on a branch per issue and open a pull request. Do not push to `main`.
9. **Commits are authored by the repo owner, with Claude as co-author.** Author every commit as
   `atomique <217944903+atomiquest@users.noreply.github.com>` (check `git config user.email` before the first
   commit and set it for this repo if it differs), and end the message with a `Co-Authored-By:` line for Claude.
   Never author a commit as Claude alone.

## Two builders, two lanes

Two Claude sessions work on this repo at once: Claude Code on the owner's machine, and a planning chat that
also builds. To stay out of each other's way:

- **Claude Code owns the Lean and on-chain track**: `Program.lean`, `tests/` (LiteSVM), the `roadmap` issues
  (#2 to #7), and anything that needs the owner's machine (Windows, long proofs, real keys).
- **The planning chat owns the lite game track**: `server/`, `docs/`, the `lite` issues, and the parts of
  `Soon/Lite.lean`, `Soon/Game.lean` and `SoonEngine.lean` those issues need.
- Before starting an issue, check it has no open pull request and no "taken by" comment, then comment
  "taken by Claude Code" (or "taken by the planning chat") on it.
- A small fix in the other lane is fine as its own small pull request. Do not fold it into a larger one.
- `README.md` and `CLAUDE.md` are shared: touch only the lines your change needs, and pull `main` first.

## Working from the roadmap

**Change of direction, 15 Dec 2026:** the heat game is being replaced by the SOON index perp
(`docs/soon-perp.md`). Definitions are in `Soon/Rumor.lean` (planning chat's lane; do not edit them from the
other lane, report what is wrong instead). Proofs go in `Soon/RumorProofs.lean` (Claude Code's lane). Work
on heat (`Soon/Lite.lean`, issue #39, pull request #52) is on hold.

**What to build first is S👀N lite** (`docs/lite-v1.md`): a play-money game off chain, where the Lean engine runs
as a binary behind a thin TypeScript server and web app. Its issues are labeled `lite`; do them in order, after
issue #1. In lite, only the engine and rules are Lean; the server and web app never compute a price, balance or
liquidation themselves. Issues #2 to #7 are the later on-chain version and wait until lite is playable.

The roadmap is the repo's GitHub issues, labeled `roadmap` or `lite`, numbered in the order to do them. Each has a "Done
when" list: the pull request is ready when every item on it is true and `lake build` and `lsk test` pass. If an
issue turns out to be wrong or too big, say so in the issue instead of quietly doing something else.
