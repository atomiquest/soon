# S👀N: notes for Claude Code

S👀N is a perp market on rumors. Each market is one vague post; its price, the SOON index, is the crowd's odds
that what the post hints at turns out real (`docs/soon-perp.md`).
The engine and rules are written in Lean 4. Read `README.md` first: it says what exists, what each theorem means and what is
not built or not proven.

Status: v0 research code. Not audited. Never describe it as safe for real funds.

## Layout

- `Soon/Engine.lean`: the risk engine, a port of the core of Percolator
  (https://github.com/aeyakovenko/percolator, Rust, Apache-2.0). Pure Lean with proofs. Unbounded `Nat`/`Int` for
  now, so it is a model and does not yet run on chain.
- `Soon/EngineFixed.lean`: the engine on Percolator's widths (u64, u128, i128) with overflow as an error; each
  operation is proven to refine the one in `Soon/Engine.lean`. lean-svm cannot compile it (128-bit values).
- `Soon/EngineLimbs.lean`: the fixed-width engine on two-word values, each operation proven equal to its
  `EngineFixed` one (same result, same error). Its accounts are still a Lean list.
- `Soon/Limbs.lean`, `Soon/LimbsMargin.lean`: 128-bit arithmetic on two `UInt64` words (pure `@[inline]` functions lean-svm compiles),
  each operation proven against the number it stands for. `LimbsProgram.lean` is a test program that runs them;
  `scripts/limbs-test.sh` compares it with Rust's `u128` in LiteSVM. It is never deployed.
  Run that script after any change to them: lean-svm has miscompiled a correct, proven function here once
  (see the top of `Soon/LimbsMargin.lean`), and only that comparison shows it.
- `Soon/Rumor.lean`, `Soon/RumorProofs.lean`, `Soon/RumorGame.lean`, `Soon/RumorGameProofs.lean`, `Soon/Court.lean`
  (claims, bonds and disputes on rulings), `SoonPerp.lean`: **the game the site runs**, the
  SOON index perp (`docs/soon-perp.md`): rules of one market, their proofs, the whole game with `Conserved`
  for every operation, and the `soon-perp` binary (`docs/perp-protocol.md`, `scripts/perp-test.sh`). Its server
  is `server/src/perpgame.ts`, `perphttp.ts`, `main.ts` and `server/public/perp.html`.
- `Soon/Tick.lean`: the tick and a ruling in the engine's own order (sync, liquidate, then decide fading; a
  ruling liquidates first), with proofs. Claude Code's lane. The binary's `tick` and `rule_real` only call it.
- `Soon/Table.lean`: what the game does to one market's engine besides trading (fresh engine, new account,
  `closeAt`, `closeAll`, `realize`, `takeOver`, payout), with proofs. Moved unchanged out of the heat game's
  `Soon/Lite.lean` and `Soon/Game.lean`, which are deleted.
- `server/`: the game server, TypeScript run directly by Node 22.18+ with no dependencies and no build step
  (erasable type syntax only). `engine.ts` is the only door to the binary; `perpgame.ts` holds the rules the
  engine does not know (who may list, the terms, evidence links, the event log); nothing in `server/` may
  compute a price, balance, margin or payout.
- `Program.lean`: the on-chain program, compiled to sBPF by lean-svm through lean-solana-kit
  (https://github.com/Lean-Client/lean-solana-kit, pinned in `lakefile.toml`). Today it is the SOON index market and its status
  (`open`, `rule`, `fade`), with no trading.
- `EngineProgram.lean`: a second on-chain program, the engine's account for one market and one account per trader
  (issue #3, first part; the owner chose this over a fixed slab), with proofs that their bytes read as the engine
  of `Soon/EngineLimbs.lean`. Separate from `Program.lean` because of the prover's limits below. Tested by
  `scripts/engine-test.sh`, which `lsk test` does not run.
- `tests/`: LiteSVM tests (Rust) that run the compiled `build/soon.so` and, in `src/bin/`, the other programs.
- `Repro/`: minimal programs that show three lean-svm problems (`docs/lean-svm-bugs.md`,
  `scripts/lean-svm-bugs.sh`). Not a default target, never deployed.

## Build and check

Needs Lean 4.36.0 (elan reads `lean-toolchain`), Rust 1.97.1+, Node 18+, and a clone of lean-solana-kit with its
`bin/` on `PATH` for `lsk`.

    lake build      # checks every proof; must pass with no `sorry`
    scripts/perp-test.sh     # the scripted SOON index game through the soon-perp binary
    scripts/limbs-test.sh    # the limb arithmetic, compiled by lean-svm, against Rust's u128
    scripts/engine-test.sh   # the engine program (EngineProgram.lean) in LiteSVM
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
  `Soon/Rumor.lean`, `Soon/RumorGame.lean`, `Soon/Court.lean` and `SoonPerp.lean` those issues need.
- Before starting an issue, check it has no open pull request and no "taken by" comment, then comment
  "taken by Claude Code" (or "taken by the planning chat") on it.
- A small fix in the other lane is fine as its own small pull request. Do not fold it into a larger one.
- `README.md` and `CLAUDE.md` are shared: touch only the lines your change needs, and pull `main` first.

## Working from the roadmap

**The game is the SOON index perp** (`docs/soon-perp.md`), live since 15 Dec 2026. The heat game it replaced
has been removed. Definitions are in `Soon/Rumor.lean`, `Soon/RumorGame.lean` and `Soon/Court.lean` (the
planning chat's lane; do not edit them from the other lane, report what is wrong instead). Proofs about them
go in `Soon/RumorProofs.lean` and `Soon/RumorGameProofs.lean` (Claude Code's lane). In the game, only the
engine and rules are Lean; the server and web page never compute a price, balance or liquidation themselves.
Issues #2 to #7 are the later on-chain version.

The roadmap is the repo's GitHub issues, labeled `roadmap` or `lite`, numbered in the order to do them. Each has a "Done
when" list: the pull request is ready when every item on it is true and `lake build` and `lsk test` pass. If an
issue turns out to be wrong or too big, say so in the issue instead of quietly doing something else.
