# S👀N

Trade it before it's real. A perp market on rumors: each market is one vague post, and its price, the SOON index,
is the crowd's odds that what the post hints at turns out real.

Written in Lean 4. Status: **v0, research code. Not audited. Do not use with real funds.**

## The game now: the SOON index (since 15 Dec 2026)

The design, the research behind it and its weak points are in [docs/soon-perp.md](docs/soon-perp.md). In short:
no outside price; the index bleeds by half every half-life (that is the funding); a moderator's ruling of
"real" settles everything at 100; a rumor nobody feeds starves and closes near zero; longs take up to 3x and
are liquidated at a slow-moving mark; shorts lock up the whole jump to 100.

| File | What it is | Checked how |
|---|---|---|
| `Soon/Rumor.lean` | The rules of one market: the bleed, the house's price line, the exact cost of a trade (rounded against the player), the fee, the mark, the three states (live, real, faded). Definitions only. | The design's numbers are evaluated by Lean in `example`s |
| `Soon/RumorProofs.lean` | Theorems about those rules. The bleed never increases. The area adds up; splitting a trade never makes it cheaper. The price stays under 100, falls with time, rises with buying. **`no_extraction`**: players as a whole who start flat, are never net short, trade in time order and end flat have paid at least zero, fees included: trading alone cannot take money from the house. **`covered_everywhere`**: a short worth at least zero at 100 is worth at least zero at every index, so a ruling never leaves it owing. The mark moves at most its step and stays under 100; a market that has ended never changes. Size bounds for a fixed-width version. **`touch_live_price`**: a market still live after a sync has a price above 0.5, so its bleed is above zero (above 0.00505 on the line) and every purchase costs more than zero and carries a fee. | 69 theorems, checked by Lean |
| `Soon/RumorGame.lean` | The whole game: wallets, one engine per market, trades along the line, the margin rule (a long's equity is measured less its exit gap), liquidation by selling along the line, ruling, fading, seasons. | 25 theorems: every operation keeps `Conserved`; a trade keeps the engine's balance sheet exact at the mark; the exit gap is exactly the shortfall of a sale against the top price |
| `Soon/RumorGameProofs.lean` | The line's theorems tied to the game. **`tradeG_charges`**: a trade moves the seat's realized PnL by the mark value of the new units less `Rumor.pay`, the house's by the opposite, and touches no other account. **`liquidateG_charges`**: a liquidation is that same sale of the whole position, then the seat is closed. Both move the players' net position by exactly the size traded and keep the table's balance sheet exact at the mark. A table still live after `syncG` is not free to trade. **`long_sale_equity`**: a long that passes the margin rule at an index and is sold along the line there keeps at least its margin, less the fee, less the lag of that index over the price; the margin covers the fee (`long_sale_floor`), and a long checked at or below the price, as a trade is, owes nothing (`long_sale_no_debt`). | 25 theorems, checked by Lean; the bound is reached in evaluated `example`s |
| `Soon/Court.lean` | Who says a post turned out real: a player's claim with a bond, a dispute with the same bond inside a six-hour window, an unchallenged claim standing by itself, the moderator deciding a disputed one, bonds returned if the market ends another way. | 28 theorems: every operation keeps the game's `Conserved` and keeps `Balanced` (the court holds exactly the bonds of the open claims) |
| `SoonPerp.lean` | The `soon-perp` binary ([docs/perp-protocol.md](docs/perp-protocol.md)). | `scripts/perp-test.sh`: two scripted games (46 replies of trading, 39 of claims and disputes), key numbers recomputed by hand |
| `server/src/perpgame.ts`, `perphttp.ts`, `main.ts`, `public/perp.html` | The server and web app: sign-up, the moderator's queue and rulings, the event log, the page. They compute no price, balance or margin. | `npm test` (5 tests through the real binary) and a headless-browser walk-through |

**Checked by running, not proven:** lazy strategies earn nothing at the true hit rate (`npm run bots` in
`server/`: bots through the real binary over 1,600 markets a row; see the design document for the table and
for the two leaks this found and closed).

**Not proven or not built for this game yet:** `no_extraction` is about the price line alone. A trade and
a liquidation are proven to charge exactly `Rumor.pay` (`Soon/RumorGameProofs.lean`), but the theorem is not
yet stated for a whole run of game operations, and nothing is proven about what fading, removal and written-off
losses pay out against the line. A seat that passes the margin rule can still
end up owing, by the mark's lag and nothing else: liquidation checks the margin at the mark, the mark trails a
falling price, and a seat whose mark is about a fifth above the price already owes while it cannot be
liquidated (the last `example` in `Soon/RumorGameProofs.lean`). The house absorbs that loss. Nothing about the server is proven. The on-chain program stores a market and its status but has no trading. The rulings
are one moderator's judgment. It is play money against a house that mints.

The **heat game** that came before (a market's price was how loud X was about a post) was removed on
15 Dec 2026: its binary, server, web page, tests and scripts are gone. Its design notes are kept in
`docs/lite-v1.md` and `docs/heat-index.md` for the record.

## The engine, and what is left of the heat game

| File | What it is | Checked how |
|---|---|---|
| `Soon/Engine.lean` | The risk engine: a Lean port of the core of [Percolator](https://github.com/aeyakovenko/percolator). Deposit, withdraw, mark-to-oracle settlement, trades against an LP, liquidation at the oracle. | 9 theorems, checked by Lean |
| `Soon/EngineFixed.lean` | The same engine on Percolator's widths: `u64` prices, `u128` capital, `i128` PnL and positions, with its bounds on price, position, vault and margin. A value that does not fit is an error, never a wrapped number. | 29 theorems, checked by Lean |
| `Soon/EngineLimbs.lean` | The fixed-width engine with every 128-bit value as two 64-bit words and every step done by the limb arithmetic. Each of its five operations is proven equal to the one in `Soon/EngineFixed.lean`: same result, same error. | 40 theorems, checked by Lean |
| `Soon/Limbs.lean`, `Soon/LimbsMargin.lean` | 128-bit arithmetic on two 64-bit words, the form lean-svm can compile. So far: unsigned add and subtract with overflow reported, compare, min; signed (two's complement) add, subtract, negate, sign test, compare, absolute value; multiply, divide by 1,000,000 and the mark PnL; the margin comparison; the equity sum. | 74 theorems, checked by Lean; and `LimbsProgram.lean`, a test program that runs them, compared with Rust's `u128` and `i128` in LiteSVM on 10,226 cases per operation (`scripts/limbs-test.sh`) |
| `Soon/Heat.lean` | Heat market rules: init (once), post, confirm (×2), deny (÷5), delist, the status words the chain stores, and the leverage caps (5x, 2x for the first hour). | 9 theorems, checked by Lean |
| `Soon/Lite.lean` | The heat game's rules. **Kept only because the SOON index game reuses three pieces** (`closeAt`, `closeAt_inv`, `playersNet`); the heat formula, the 12-hour market and the house quote in it are no longer used by anything. Moving those three pieces out and deleting the rest is a refactor that touches the game's proofs; not done. | 39 theorems, checked by Lean |
| `Soon/Game.lean` | The heat game's wallets and tables. **Kept because the SOON index game reuses its engine-level pieces** (seating an account, taking over a position, closing every account, paying out, and their theorems). Its own `Game`, `Table` and operations are no longer used. Same refactor as above. | 35 theorems, checked by Lean |
| `Program.lean` | The on-chain market, compiled to Solana bytecode with [lean-solana-kit](https://github.com/Lean-Client/lean-solana-kit). One 80-byte account per post: the authority, the opening level, the slope, the half-life, the open time, the mark and a status word (0 uninitialized, 1 live, 2 real, 3 faded). Three instructions: `open`, `rule` (the authority rules it real) and `fade` (anyone, once the price computed from the stored fields and the cluster's clock is at or below 0.5). No trading on chain. | 13 theorems: the 64-bit arithmetic is `Rumor.bleed`, `Rumor.price` and `Rumor.follow` (`touch_on_chain`), and what each instruction requires and stores (`open_ok`, `rule_ok`, `fade_ok`); 102 LiteSVM checks, among them 3,034 markets compared with the rules; the build is tested, **not** proven to match its source (`lsk prove` prints `bytecode: NOT PROVEN`) |

### What the engine proofs say

`Inv o e` is the balance sheet at heat `o`: vault + written-off losses = what every account is worth + insurance.

- `deposit_inv`, `withdraw_inv`, `trade_inv`, `liquidate_inv`, `settle_inv`: each operation keeps it exact.
- `withdraw_le_capital`: nobody withdraws more than their own capital, and the vault pays exactly that.
- `trade_netPos`: every long opened has its short.
- `markPnl_zero_sum`: a long and its matching short, settled from the same mark, net to exactly zero.
- `liquidate_flat`: a liquidated account ends with no position and no debt; what it could not pay is in `lossAccum`.

### What the fixed-width proofs say

Conservation is not proven a second time. Each bounded operation is proven to be the unbounded one whenever it
succeeds, so the engine theorems above hold for it as they stand.

- `depositF_refines`, `withdrawF_refines`, `settleAtF_refines`, `tradeF_refines`, `liquidateF_refines`: a
  bounded step that succeeds is the step of `Soon/Engine.lean` on the same numbers, with the same result.
- `depositF_inv`, `withdrawF_inv`, `settleAtF_inv`, `tradeF_inv`, `liquidateF_inv`, `withdrawF_le_capital`: the
  balance sheet and the withdrawal limit, carried over.
- `u128?_iff`, `i128?_iff`: a value is stored exactly when it fits its width; otherwise the operation returns
  `Err.overflow`. `depositF_vault_le`: a deposit never takes the vault past `MAX_VAULT_TVL`.
- `step_error`: an operation that fails leaves the engine as it was.

### What the limb proofs say

`W128` is an unsigned 128-bit value as two words, standing for `hi × 2^64 + lo` (`toNat`).

- `addC_spec`, `subB_spec`: the wrapped result and the carry (or borrow) together are the true sum (or
  difference).
- `add?_ok`, `add?_none_iff`: checked addition returns the true sum, and fails exactly when the sum is
  `2^128` or more. `sub?_ok`, `sub?_none_iff`: the same for subtraction, failing exactly when `b > a`.
- `lt_iff`, `le_iff`, `isZero_iff`, `min_toNat`: comparisons and min are those of the numbers.
- `toNat_inj`: two values that stand for the same number are the same two words.

`S128` is a signed 128-bit value on the same two words, in two's complement (`toInt`).

- `add?_ok`, `add?_none_iff`, `sub?_ok`, `sub?_none_iff`: signed addition and subtraction return the true
  result, and fail exactly when it is outside `[-2^127, 2^127)`.
- `neg?_ok`, `neg?_none_iff`, `abs?_ok`, `abs?_none_iff`: negation and the signed absolute value fail exactly
  for `-2^127`. `natAbs_toNat`: the absolute value as an unsigned number always fits.
- `isNeg_iff`, `lt_iff`, `le_iff`, `isZero_iff`: the sign test and comparisons are those of the integers.
- `ofW?_ok`, `ofW?_none_iff`, `toW?_ok`, `toW?_none_iff`: converting between unsigned and signed fails exactly
  when the value does not fit the other reading.

Multiply and divide:

- `mulWide_toNat`: the 128-bit product of two words is the product. `mulWord?_ok`, `mulWord?_none_iff`: a word
  times a 128-bit value, failing exactly when the product is `2^128` or more.
- `div1e6_toNat`: division by 1,000,000 is the quotient rounded down.
- `markPnl?_ok`, `markPnl?_none_iff`: the mark PnL on limbs is `(oracle − entry) × position / 1,000,000`
  truncated toward zero, and fails exactly when the product is outside `[-2^127, 2^127)`. That is the
  condition under which `markPnlF` in `Soon/EngineFixed.lean` reports overflow.

The margin comparison (`Soon/LimbsMargin.lean`):

- `mul128?_ok`, `mul128?_none_iff`: the product of two 128-bit values, failing exactly when it is `2^128` or
  more.
- `marginOk?_ok`: the comparison says yes exactly when `|position| × price × bps ≤ equity × 10000 × 1000000`
  and `0 ≤ equity`, which is `marginOk` in `Soon/Engine.lean`. `marginOk?_none_iff`: it fails exactly when one
  of the two sides is `2^128` or more, which is when `marginOkF` in `Soon/EngineFixed.lean` reports overflow.
- Each side is formed in 128 bits with overflow reported. A wider intermediate is not needed for that, and a
  comparison that avoided the products would accept inputs the fixed-width engine refuses.
- `equity?_ok`, `equity?_none_iff`: capital + PnL + mark as one signed value, failing exactly when the total
  is outside `[-2^127, 2^127)`. An intermediate sum that does not fit is not a failure, as in `EngineFixed`.
  `tsub_toNat`: subtraction that stops at zero.

The engine on limbs (`Soon/EngineLimbs.lean`):

- `depositL_eq`, `withdrawL_eq`, `settleAtL_eq`, `tradeL_eq`, `liquidateL_eq`: each operation on limbs equals
  its `EngineFixed` operation on the values the limbs stand for. Equal means the same engine when it succeeds
  and the same error when it fails, overflow included.
- `depositL_refines` and the other four: so a limb step that succeeds is the step of `Soon/Engine.lean`.
  `depositL_inv` and the other four: the balance sheet holds for the engine on limbs, by the engine's own
  theorems.

### What the market program proofs say

- `bleed64_eq`, `price64_eq`, `mark64_eq`: the program's arithmetic on 64-bit words gives exactly
  `Rumor.bleed`, `Rumor.price` at net position zero and `Rumor.follow`, for every line `open` accepts and
  every time. Nothing wraps: that is what the bounds `open` checks are for (`open_allowed`: such a line is
  `Rumor.allowed` at zero and `Rumor.Sized`).
- `touch_on_chain`: for a market that never traded, `Rumor.touch` gives the price the program computes, the
  mark it stores on a fade, and fades the market exactly when the program's test says so.
- `open_ok`: when `open` succeeds, the signer signed, the account is the program's, 80 bytes with a status
  word of zero, and the line is within bounds; afterwards it stores the signer as authority, the line, the
  cluster's clock as the open time, the opening level as the mark, and status live.
- `rule_ok`: when `rule` succeeds, the stored authority signed, the market was live and its price above 0.5;
  afterwards the mark is 100 and the status real.
- `fade_ok`: when `fade` succeeds, the market was live and its price at or below 0.5; afterwards the mark is
  where `Rumor.follow` puts it and the status faded. Nobody has to sign.
- In `Soon/RumorProofs.lean`: `touch_not_live` and `touch_status` (a market that has ended never changes and
  never becomes live again).

### What the heat rules' proofs say (`Soon/Lite.lean`, no longer used by the game)

Heat is `100 × log2 (1 + S)` rounded down to one decimal, never below 1.0, where `S` is 3 × new quotes + new
replies + new reposts over the last 6 hours (since the market opened, if it is younger).

- `log2x1000_bound`: the logarithm is exact. With `t = Nat.log2 (n ^ 1000)`, `2^t ≤ n^1000 < 2^(t+1)`, so
  `t / 10` is the true `100 × log2 n` rounded down to one decimal: below it by less than 0.1, never above.
  The bound is stated with integer powers because there are no real numbers in this code.
  `log2x1000_unique`: no other integer satisfies it.
- `heatOf_ge_one`, `heatOf_mono`: heat is at least 1.0, and more engagement never means less heat.
- `heat_nonincreasing`, `heatAt_nonincreasing`: if the latest reading shows the same counters as an earlier
  one, heat is no higher than it was then. `record_ordered`: every market built by `openMarket` and `record`
  keeps its readings in the order this needs (a counter X reports lower than before is stored as unchanged).
- `closed_is_final`: 12 hours after opening, a market takes no reading and no trade, and its heat is the last
  heat whatever the time.
- `mid_round_trip`, `quote_round_trip`: the house's price is heat moved by how one-sided the players are, plus
  or minus 0.5% of heat. Buying and selling back the same size at the same heat happens at the same mid, so a
  round trip only loses the two spreads. `mid_mono`: the more the players hold, the more the next unit costs.
  `tradeHouse_inv`: a trade against the house keeps the balance sheet exact. The earlier `quote_house_edge`
  (the house never loses on execution) no longer holds and was removed on purpose: with a price that follows
  demand, the house can sell below heat when players are net short.
- `tradeAt_inv`, `closeAt_inv`, `closePosition_inv`, `paySpotter_inv`, `seasonReset_inv`: trading, closing a
  position at the last heat, the 250 spotter bonus and the season reset each keep the balance sheet exact.
- `closeAt_flat`: a closed position leaves no position and no debt. `seasonReset_balances`: after a reset
  every player has exactly 10,000 and the house LP its set balance. `seasonReset_needs_flat`: a reset is
  refused while any position is open.

### What the heat game's proofs say (`Soon/Game.lean`, engine-level pieces still used)

`Conserved g`: wallets + table vaults + burned = minted. No play money appears or disappears unaccounted for.

- Every operation keeps it: `addPlayer_conserved`, `openTable_conserved`, `fund_conserved`,
  `defund_conserved`, `tradeG_conserved`, `recordG_conserved`, `liquidateG_conserved`, `closeTable_conserved`,
  `voidTable_conserved`, `cashOut_conserved`, `seasonReset_conserved`. `settle_once`: a settled table cannot be paid out twice.
- Each market has an engine of its own, so a player can lose at a table at most what they moved into it.
  `freshEngine_inv`, `addAccount_inv`, `fundTable_inv`, `takeOver_inv` and `closeAll_inv` show the table
  operations keep that engine's balance sheet (`Inv`).
- `takeOver_netPos`: when the house takes over a liquidated position, net open interest stays zero.
- `payout_eq_equity`: a closed account is paid exactly what it was worth.
- `realize_inv`: turning a flat account's profit into capital, so a player can cash out before the market
  closes, changes nothing on the engine's balance sheet. `realize` is the game's own rule, not Percolator's,
  which releases profit gradually.

### The build does not yet have a proof that it matches its source

`lsk prove` has **not** printed `bytecode: PROVEN` for the market program. The build is tested (the 102
LiteSVM checks), not proven to match `Program.lean`.

Recorded on 2026-12-15, `build/soon.so` 2968 bytes, sha256 `84f3f81fe0b7...`, lean-solana-kit `v0.2.0`, on a
32-thread, 32 GB Windows machine:

- The source theorems pass: all 13 rest on Lean's standard axioms only.
- A first build, which read the clock before it read the accounts, failed in the bytecode step after about
  40 seconds with "maximum recursion depth has been reached". Replacing the clock read by an account read made
  that build prove, so the program now reads every account before the clock (the header of `Program.lean`
  says so).
- On the build as it is now the bytecode step fails: `bytecode: NOT PROVEN` after 1 hour 42 minutes and
  7.1 GB, with 167 goals left open. The open goals are about memory after a write to the stack (the first
  one asks that the accounts read the same after the program saves a word at stack address `0x200000fd0`,
  before the owner check). So reading the accounts before the clock was not enough: the compiled program
  also keeps values on the stack, and the prover does not carry account reads across those writes. An
  earlier run of the same build was cut off by a restart after 2 hours 34 minutes with no verdict.

The heat oracle this program replaces was proven on 2026-12-14 (2312 bytes, 2.5 minutes, 2.6 GB). That proof
says nothing about this program.

### What is not proven or not built (engine and on-chain track)

- The balance sheet across a heat *move* for accounts settled at different marks. Division truncates, so this is
  off by dust; Percolator bounds it with `MAX_ROUNDING_SLACK`. Not ported.
- From Percolator, not ported: funding, PnL warmup, ADL/socialization, the keeper crank, fees and the insurance
  waterfall, risk-reduction mode, the matcher interface. `Soon/Engine.lean` uses unbounded `Nat`/`Int`, so it
  is a model: it is not the code that runs on chain.
- `Soon/EngineFixed.lean` is not that code yet either. It fixes the widths and when an operation must refuse,
  but it holds a 128-bit value as one `BitVec 128` and checks range on the true number. lean-svm compiles
  64-bit words only. `Soon/EngineLimbs.lean` is that engine on two-word values, proven equal to it. It is
  still not the code that runs on chain: its accounts are a Lean list, not account data, and its operations
  as a whole are not compiled or run by anything (the limb arithmetic they use is; see the next two points).
  Nothing uses the fixed-width engine: the lite game runs on the unbounded one.
- lean-svm also miscompiled the first way the equity sum was written (two 128-bit additions with their
  carries): the compiled program failed on 0 + 0 + 0. It is now written on single words, which compiles to
  code that agrees with Rust. And one way of naming a pair of results did not compile at all ("expected
  scalar value for register"). Three compiler problems in one small file of arithmetic is a warning about
  compiling the engine itself.
- lean-svm miscompiled one way of writing the margin comparison: with the two sides passed as optional values
  to a helper function, the compiled program answered "yes" where the answer is "no" (kit `v0.2.0`, lean-svm
  `0b534f9`). The Lean function was right and proven; the compiled code was wrong, and only the comparison
  with Rust in `scripts/limbs-test.sh` showed it. The comparison is now written with `Option.bind`, which
  compiles to code that agrees with Rust on every case tried. Other code may hit the same bug, so a proof
  about a Lean function is not a proof about what lean-svm makes of it.
- `LimbsProgram.lean` is tested, not proven: it is compared with Rust's `u128` and `i128` on edge cases and random
  values, and nothing proves its build matches its source (`lsk prove` is run for `Program.lean` only).
- The bounded engine can refuse where the unbounded one would not (overflow, a price or position past
  Percolator's bounds). The proofs go one way only: nothing shows it accepts every step that fits.
- The on-chain program is only the market and its status: no trading, no positions, no tokens. The engine is
  not wired to accounts or token transfers yet. With no trading the players' net position is zero, so the
  on-chain price is the bleed times the opening level; the stored slope is not read.
- Nothing proves that `build/soon.so` does what `Program.lean` says (see the section above). When `lsk prove`
  does pass, it proves the build against the kit's Lean semantics of sBPF, which are tested against Agave and
  not proven equal to it, and it says nothing about compute limits or memory faults.
- `open` takes an account that already exists (allocated, owned by the program, 80 zero bytes) and whoever
  signs first becomes its authority; the program does not create the account itself, and the tests allocate
  it directly. Allocate and `open` in one transaction. `open` checks only the status word for zero, not all 80
  bytes.
- `open_ok`, `rule_ok` and `fade_ok` say what is required and what is stored. They do not say that no other
  byte changes (the clock is read into 40 bytes of stack, so the old "no other byte of memory changed" would
  need an assumption about where the stack is), nor that `rule` and `fade` leave the line and the open time
  as they were. The LiteSVM tests compare all 80 bytes after every instruction.
- The program reads the cluster's clock as an unsigned number; a negative Unix time would read as a very
  late one. A clock behind the open time counts as no time passed.
- A faded market keeps the mark where `Rumor.follow` left it, which trails the price: a market with a
  half-life of a minute that opens at 99 fades with a mark of 91. That is `Rumor.touch` as written, and the
  same question as for the game (does a faded market settle at the mark or at the price).
- Lite, the house is the mint: each table's LP is created with 1,000,000 play USDC and what it ends with is
  burned. `Conserved` accounts for that; nothing limits how much the house can lose.
- Lite, `takeOver` is not from Percolator: a liquidated position moves to the house LP at the current heat.
  `Soon/Lite.lean`'s `paySpotter` and `seasonReset` (engine-level) are not used by the game, which pays the
  bonus into the wallet and resets wallets.
- Lite, `closeAt` is not from Percolator: it is `liquidate`'s close-out without the margin test. A profit it
  realizes stays in `pnl`; the game's `realize` moves it to capital when a player cashes out. Percolator
  releases profit gradually (warmup) to blunt manipulation; that is not ported, so a player can take a profit
  out at once. Fine for play money, not for real money.
- The judge (`server/src/judge.ts`) has never been run against a real model: there is no key here. Its tests
  use a stand-in. In the SOON index game it only advises the moderator on a post's text, and refuses off-limits
  topics; `npm run judge:eval` in `server/` would measure a real model on the 34-post test set.
- The server and web page are tested, not proven (see the SOON index section above for what they are).

## Build

Needs Lean 4.36.0 (elan), Rust for tests, and a clone of lean-solana-kit for `lsk`.

    lake build          # checks every proof
    scripts/perp-test.sh     # builds soon-perp and replays the two scripted games in tests/perp/
    scripts/limbs-test.sh    # compiles LimbsProgram.lean with lean-svm and compares it with Rust's u128 in LiteSVM
    (cd server && npm test)  # the game server end to end against the binary (Node 22.18+)
    (cd server && npm run bots)  # what a no-skill strategy earns; if it multiplies its money, the rules are broken
    lsk build           # build/soon.so
    lsk test            # the 102 LiteSVM checks (needs rustc 1.97.1+; with 1.97.0 add --ignore-rust-version to cargo)

## Play it locally

    lake build soon-perp
    cd server && SOON_ADMIN=pick-a-key npm start                     # real time
    cd server && SOON_ADMIN=pick-a-key SOON_SPEED=600 npm start      # a quick demo: a day lasts 2.4 minutes

Open `http://localhost:8787/#admin`, enter the key, list a post (any recent x.com post link, one line saying
what counts as real), then open `http://localhost:8787` in another window and trade it.

On Windows the binary is `.lake\build\bin\soon-perp.exe` (the server finds it). Stop the server before
rebuilding: Windows will not replace the binary while it runs. `scripts/perp-test.sh` and `lsk` are shell
scripts: run them from Git Bash.

The same actions are an API (`server/src/perphttp.ts`): `POST /api/signup {"name"}` gives a token;
`GET /api/state`; `POST /api/fund`, `/api/trade`, `/api/quote`, `/api/cashout`, `/api/call`, `/api/dispute`
with `Authorization: Bearer <token>`. Amounts and sizes are whole millionths. It is play money.

## Running it for other people

- **The moderator.** Start the server with `SOON_ADMIN=<a long random key>`. Add `#admin` to the game's address
  and enter the key. There you list a post (an x.com link under a week old, one line saying what counts as
  real, how fast it bleeds), approve or reject posts players send, rule a post real with a link to the
  evidence, decide disputed calls, remove a market, block an account, and end the
  season. Without `SOON_ADMIN` nobody can list a post.
- **Calls.** Any player can call a post real with a 500 bond and a link; if nobody disputes within 6 hours it
  stands. See the SOON index section and `docs/soon-perp.md`.
- **Notices.** Each player sees what happened to them while they were away: liquidated, a market ruled real,
  faded or removed, a call made or settled. Notices are rebuilt from the saved game on restart.
- **Seasons.** A season is one week. When the week is up no new market is listed; once the last market has
  ended, the season ends by itself: the top three are recorded and shown, everyone goes back to 10,000.
- **AI advice (optional).** With `SOON_JUDGE_KEY`, `SOON_JUDGE_MODEL` and `SOON_JUDGE_API_VERSION` set, the
  moderator's queue shows a model's opinion on how vague a sent post's text is. Never run against a real model
  yet. Keep keys in the environment; never commit them.
- **Sign-ups** are limited to 5 an hour per address.

## Try it in the browser (GitHub Codespaces)

On the repository page: Code, Codespaces, "Create codespace on main". The first start installs Lean and builds
the engine, which takes several minutes. Then the game starts in a terminal and opens in a new browser tab (if
the browser blocks the pop-up, open the Ports tab and click the address next to 8787). To give
someone else the address, open the Ports tab, right-click port 8787, set Port Visibility to Public and copy the
address. Anyone with that address can play while the codespace is running; it stops when idle.

First run on 2026-12-14: the build and the server start worked. The editor's built-in preview pane cannot show
the game while the port is private (it tries to frame GitHub's sign-in), so the game opens in a browser tab.

## A real address

`Dockerfile` builds the whole game as one container, and `render.yaml` runs it on Render's free plan with the
saved game kept in a private GitHub repository. Steps and limits: [docs/deploy.md](docs/deploy.md).

## Credits

See `NOTICE`.
