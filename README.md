# S👀N

Trade it before it's real. A perp market on rumors: the price of a market is how loud X is about one vague post.

Written in Lean 4. Status: **v0, research code. Not audited. Do not use with real funds.**

## What is here

| File | What it is | Checked how |
|---|---|---|
| `Soon/Engine.lean` | The risk engine: a Lean port of the core of [Percolator](https://github.com/aeyakovenko/percolator). Deposit, withdraw, mark-to-oracle settlement, trades against an LP, liquidation at the oracle. | 9 theorems, checked by Lean |
| `Soon/Heat.lean` | Heat market rules: init (once), post, confirm (×2), deny (÷5), delist, the status words the chain stores, and the leverage caps (5x, 2x for the first hour). | 9 theorems, checked by Lean |
| `Program.lean` | The on-chain heat oracle, compiled to Solana bytecode with [lean-solana-kit](https://github.com/Lean-Client/lean-solana-kit). One market account per rumor, created by `init`: 32 bytes of oracle authority, the heat, and a status word (0 uninitialized, 1 live, 2 confirmed, 3 denied, 4 delisted). | 2 theorems (`post_ok`, `init_ok`) + 29 LiteSVM tests |

### What the engine proofs say

`Inv o e` is the balance sheet at heat `o`: vault + written-off losses = what every account is worth + insurance.

- `deposit_inv`, `withdraw_inv`, `trade_inv`, `liquidate_inv`, `settle_inv`: each operation keeps it exact.
- `withdraw_le_capital`: nobody withdraws more than their own capital, and the vault pays exactly that.
- `trade_netPos`: every long opened has its short.
- `markPnl_zero_sum`: a long and its matching short, settled from the same mark, net to exactly zero.
- `liquidate_flat`: a liquidated account ends with no position and no debt; what it could not pay is in `lossAccum`.

### What the heat oracle proofs say

- `init_ok`: when `init` succeeds, the signer signed, the market account is the program's and its 48 bytes were
  all zero; afterwards it stores the signer as authority, heat 0 and status live, and no other byte of memory
  changed.
- `post_ok`: when `post` succeeds, the market's stored authority signed, the market was live, the heat is the
  posted value and no other byte changed.
- In `Soon/Heat.lean`: `init_twice` (a market is initialized once), `code_zero_iff` (only an uninitialized
  market is stored as status 0) and `settled_is_final` (a market that is not live, settled or never
  initialized, does not move).

### What is not proven or not built

- The balance sheet across a heat *move* for accounts settled at different marks. Division truncates, so this is
  off by dust; Percolator bounds it with `MAX_ROUNDING_SLACK`. Not ported.
- From Percolator, not ported: funding, PnL warmup, ADL/socialization, the keeper crank, fees and the insurance
  waterfall, risk-reduction mode, the matcher interface, 128-bit overflow bounds. The engine uses unbounded
  `Nat`/`Int`, so it is a model: it is not yet the code that runs on chain.
- The on-chain program is only the heat oracle. The engine is not wired to accounts or token transfers yet.
- `lsk prove`'s automatic proof that the compiled bytecode matches `Program.entrypoint` did not finish in 9
  minutes on a 2-core, 7 GB machine. The build is tested, not proven to match its source.
- `init` takes an account that already exists (allocated, owned by the program, all zeros) and whoever signs
  first becomes its authority; the program does not create the account itself, and the tests allocate it
  directly. Allocate and `init` in one transaction.
- `confirm`, `deny` and `delist` have LiteSVM tests but no theorem like `post_ok`, and nothing proves that
  `Program.lean` follows `Soon/Heat.lean`: the two state the same rules separately.
- No playable game yet. `docs/lite-v1.md` is the plan for the first one (play money, off chain); not built.
- Nothing computes the heat index yet. `docs/heat-index.md` is a draft specification of it (formula, listing,
  settlement, oracle trust, data access); none of it is built, and the on-chain changes it needs are listed there.

## Build

Needs Lean 4.36.0 (elan), Rust for tests, and a clone of lean-solana-kit for `lsk`.

    lake build          # checks every proof
    lsk build           # build/soon.so
    lsk test            # the 29 LiteSVM tests (needs rustc 1.97.1+; with 1.97.0 add --ignore-rust-version to cargo)

## Credits

See `NOTICE`.
