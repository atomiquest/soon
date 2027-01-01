# S👀N

**Play it: https://tradesoon.onrender.com** (play money, a name is all it takes; the free server sleeps, so the first load can take a minute)

Trade it before it's real. A perp market on rumors: each market is one vague post, and its price, the SOON index,
is the crowd's odds that what the post hints at turns out real.

Written in Lean 4. Status: **v0, research code. Not audited yet 👀. Do not use with real money yet 👀.**

**What exactly is proven, in plain words, what is not, and how to check it yourself: [PROOFS.md](PROOFS.md).**

## The game now: the SOON index (since 15 Dec 2026)

The design, the research behind it and its weak points are in [docs/soon-perp.md](docs/soon-perp.md). In short:
no outside price; the index bleeds by half every half-life (that is the funding); a moderator's ruling of
"real" settles everything at 100; a rumor nobody feeds starves and closes near zero; longs take up to 3x and
are liquidated at a slow-moving mark; shorts lock up the whole jump to 100.

| File | What it is | Checked how |
|---|---|---|
| `Soon/Rumor.lean` | The rules of one market: the bleed, the house's price line, the exact cost of a trade (rounded against the player), the fee, the mark, the three states (live, real, faded), the floor under the shorts (`shortFloor`, 2.0; `underFloor`). Definitions only. | The design's numbers are evaluated by Lean in `example`s |
| `Soon/RumorProofs.lean` | Theorems about those rules. The bleed never increases. The area adds up; splitting a trade never makes it cheaper. The price stays under 100 while the players' net position is on the line, never rises with time alone, and never falls with buying. **`no_extraction`**: players as a whole who start flat, are never net short, trade in time order and end flat have paid at least zero, fees included: trading alone cannot take money from the house. **`covered_everywhere`**: a short worth at least zero at 100 is worth at least zero at every index up to 100, so a ruling never leaves such a short owing (that every short seat stays so after every operation is not proven). The mark moves at most its step and stays under 100; a market that has ended never changes. Size bounds for a fixed-width version. **`floor_keeps_above`**: a trade that is not under the floor cannot take a price above 0.5 to 0.5 when the price at net zero is above 0.5; a purchase, and a sale that leaves the players flat or net long, are never under the floor. **`touch_live_price`**: a market still live after a sync has a price above 0.5, so its bleed is above zero (above 0.00505 on the line) and every purchase costs more than zero and carries a fee. | 76 theorems, checked by Lean |
| `Soon/RumorGame.lean` | The whole game: wallets, one engine per market, trades along the line, the margin rule (a long's equity is measured less its exit gap), liquidation by selling along the line, the floor under the shorts (a sale that leaves the players net short with the price under 2.0 is refused; a liquidation sells only what that lets through and the house takes over the rest for nothing), ruling, fading, seasons. | 26 theorems: every operation keeps `Conserved`; a trade keeps the engine's balance sheet exact at the mark; the exit gap is exactly the shortfall of a sale against the top price |
| `Soon/RumorGameProofs.lean` | The line's theorems tied to the game. **`tradeG_charges`**: a trade moves the seat's realized PnL by the mark value of the new units less `Rumor.pay`, the house's by the opposite, and touches no other account. **`liquidateG_charges`**: a liquidation is that same sale of the whole position, then the seat is closed. Both move the players' net position by exactly the size traded and keep the table's balance sheet exact at the mark. A table still live after `syncG` is not free to trade. **`long_sale_equity`**: a long that passes the margin rule at an index and is sold along the line there keeps at least its margin, less the fee, less the lag of that index over the price; the margin covers the fee (`long_sale_floor`), and a long checked at or below the price, as a trade is, owes nothing (`long_sale_no_debt`). **`selling_cannot_fade`**: at one moment, a live market whose price and whose price at net zero are above 0.5 is still live after any sequence of accepted trades, liquidations and syncs, and a sync does not mark it faded. **`liquidateFloorG_equity`**: a long liquidated at the floor is paid the line's price for the part the floor lets through and nothing for the rest; the units the house takes over cost it nothing. | 38 theorems, checked by Lean; the bound is reached in evaluated `example`s |
| `Soon/Tick.lean` | The tick and a ruling, in the engine's own order: bring a market to now, liquidate, then decide whether it has faded; a ruling does the same first. | 50 theorems. **`tick_live_above_half`**: after a tick, every market still live has its price above 0.5. **`prepG_margined`**, **`ruleAt_margined`**: a ruling is made on a market where every long holds its maintenance margin; a long that did not was liquidated first. The ledger and the court's bonds hold through both. |
| `Soon/Court.lean` | Who says a post turned out real: a player's claim with a bond, a dispute with the same bond inside a six-hour window, an unchallenged claim standing by itself, the moderator deciding a disputed one, bonds returned if the market ends another way. | 28 theorems: every operation keeps the game's `Conserved` and keeps `Balanced` (the court holds exactly the bonds of the open claims) |
| `SoonPerp.lean` | The `soon-perp` binary ([docs/perp-protocol.md](docs/perp-protocol.md)). | `scripts/perp-test.sh`: three scripted games (46 replies of trading, 39 of claims and disputes, 89 at the floor under the shorts), key numbers recomputed by hand, and two scripts for what the fuzzer found (a liquidation that fades a market, a ruling with a long under its margin); `npm run fuzz` in `server/`: random commands through the binary with the ledger, the seats, the shorts' cover, the leaderboard and a replay checked after every step |
| `server/src/perpgame.ts`, `perphttp.ts`, `main.ts`, `public/perp.html` | The server and web app: sign-up, the moderator's queue and rulings, the event log, the page. They compute no price, balance or margin. | `npm test` (5 tests through the real binary) and a headless-browser walk-through |
| `server/src/traffic.ts` | Daily visitor counts for the moderator's page (opens, rough unique visitors, sign-ups, traders, where they came from). No cookies, no outside tracker; a salted hash of the address is kept for the current day only, never the address. | `npm test` (3 tests) |

**Checked by running, not proven:** lazy strategies earn nothing at the true hit rate (`npm run bots` in
`server/`: bots through the real binary over 1,600 markets a row; see the design document for the table and
for the two leaks this found and closed). The same script runs a mob of 20 accounts shorting every market at
its opening: with the floor under the shorts it loses at openings of 8 and 15, where before it won and closed
the market within the hour, and it still loses when it brings a leveraged long of its own to be liquidated.

**Not proven or not built for this game yet:** `no_extraction` is about the price line alone. A trade and
a liquidation are proven to charge exactly `Rumor.pay` (`Soon/RumorGameProofs.lean`), but the theorem is not
yet stated for a whole run of game operations, and nothing is proven about what fading, removal and written-off
losses pay out against the line. A seat that passes the margin rule can still
end up owing, by the mark's lag and nothing else (below). `selling_cannot_fade` is about
one moment: a market held at the floor still fades about two half-lives later, and while the net position is
below zero at the floor a long cannot sell until somebody buys. That a liquidation at the floor sells as much
as the floor allows is shown by evaluated examples, not proven, and nothing is proven about what the units the
house takes over there do to the rest of a market's life (`docs/soon-perp.md`, last section). The owing: liquidation checks the margin at the mark, the mark trails a
falling price, and a seat whose mark is about a fifth above the price already owes while it cannot be
liquidated (the last `example` in `Soon/RumorGameProofs.lean`). The house absorbs that loss. Nothing about the server is proven. The on-chain program stores a market and its status but has no trading. The rulings
are one moderator's judgment. It is play money against a house that mints.

The **heat game** that came before (a market's price was how loud X was about a post) was removed on
15 Dec 2026: its binary, server, web page, tests and scripts are gone. Its design notes are kept in
`docs/lite-v1.md` and `docs/heat-index.md` for the record.

## The engine

| File | What it is | Checked how |
|---|---|---|
| `Soon/Engine.lean` | The risk engine: a Lean port of the core of [Percolator](https://github.com/aeyakovenko/percolator). Deposit, withdraw, mark-to-oracle settlement, trades against an LP, liquidation at the oracle. | 9 theorems, checked by Lean |
| `Soon/EngineFixed.lean` | The same engine on Percolator's widths: `u64` prices, `u128` capital, `i128` PnL and positions, with its bounds on price, position, vault and margin. A value that does not fit is an error, never a wrapped number. | 29 theorems, checked by Lean |
| `Soon/EngineLimbs.lean` | The fixed-width engine with every 128-bit value as two 64-bit words and every step done by the limb arithmetic. Each of its five operations is proven equal to the one in `Soon/EngineFixed.lean`: same result, same error. | 40 theorems, checked by Lean |
| `Soon/Limbs.lean`, `Soon/LimbsMargin.lean` | 128-bit arithmetic on two 64-bit words, the form lean-svm can compile. So far: unsigned add and subtract with overflow reported, compare, min; signed (two's complement) add, subtract, negate, sign test, compare, absolute value; multiply, divide by 1,000,000 and the mark PnL; the margin comparison; the equity sum. | 74 theorems, checked by Lean; and `LimbsProgram.lean`, a test program that runs them, compared with Rust's `u128` and `i128` in LiteSVM on 10,226 cases per operation (`scripts/limbs-test.sh`) |
| `Soon/Table.lean` | What the SOON index game does to one market's engine besides trading: a fresh engine with the house LP, a new account, closing one position or all of them at a price, turning a flat account's profit into capital, the house taking over a position, and paying closed accounts into wallets. Moved here unchanged from the heat game's `Soon/Lite.lean` and `Soon/Game.lean`, which are deleted. | 17 theorems, checked by Lean |
| `Program.lean` | The on-chain market, compiled to Solana bytecode with [lean-solana-kit](https://github.com/Lean-Client/lean-solana-kit). One 80-byte account per post: the authority, the opening level, the slope, the half-life, the open time, the mark and a status word (0 uninitialized, 1 live, 2 real, 3 faded). Three instructions: `open`, `rule` (the authority rules it real) and `fade` (anyone, once the price computed from the stored fields and the cluster's clock is at or below 0.5). No trading on chain. | 13 theorems: the 64-bit arithmetic is `Rumor.bleed`, `Rumor.price` and `Rumor.follow` (`touch_on_chain`), and what each instruction requires and stores (`open_ok`, `rule_ok`, `fade_ok`); 102 LiteSVM checks, among them 3,034 markets compared with the rules; the build is tested, **not** proven to match its source (`lsk prove` prints `bytecode: NOT PROVEN`) |
| `EngineProgram.lean` | The engine's state on chain, a second program (issue #3, first part): one 128-byte account per market with the totals of `Soon/EngineLimbs.lean`'s engine, and one 128-byte account per trader that names its engine and its owner, as in today's Percolator. Instructions: `init` (by the market's authority), add a user, add an LP. No deposits, trades or tokens yet: every balance it writes is zero. | Theorems: `init_ok` and `add_ok` (what each requires and stores, and that no other word of memory changes), `add_other` (every other trader's account is as it was), `add_engine`, `add_model` and `add_inv` (whatever the other traders hold, it is the same engine with one empty account added, `Table.addAccount`, and the books stay balanced). `scripts/engine-test.sh`: 100 LiteSVM checks, next to the real market program |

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

### What the proofs about one market's engine say (`Soon/Table.lean`)

- `freshEngine_inv`, `addAccount_inv`, `closeAt_inv`, `closeAll_inv`, `realize_inv`, `takeOver_inv`: a new
  engine, a new account, closing one position or every position, realizing profit and a takeover each keep
  the engine's balance sheet (`Inv`) exact. `deposit_vault`, `closeAt_vault`, `closeAll_vault`,
  `realize_vault`, `takeOver_vault` say what each does to the vault (only a deposit changes it).
- `closeAt_flat`: a closed position leaves no position and no debt, so the account's worth no longer depends
  on the price.
- `takeOver_netPos`: when the house takes over a position, net open interest stays what it was.
- `payout_eq_equity`: a closed account is paid exactly what it was worth. `payAll_sum`: paying out adds to
  the wallets exactly the total paid.
- `realize` is the game's own rule, not Percolator's, which releases profit gradually.

The heat game's own rules and proofs (the heat formula, the 12-hour market, the house quote, its `Conserved`)
were deleted with `Soon/Lite.lean` and `Soon/Game.lean`; they are in the git history before this change.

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
  Nothing uses the fixed-width engine: the game runs on the unbounded one.
- lean-svm also miscompiled the first way the equity sum was written (two 128-bit additions with their
  carries): the compiled program failed on 0 + 0 + 0. It is now written on single words, which compiles to
  code that agrees with Rust. And one way of naming a pair of results did not compile at all ("expected
  scalar value for register"). Three compiler problems in one small file of arithmetic is a warning about
  compiling the engine itself. Each is cut down to a small program in `Repro/`, written up in
  [docs/lean-svm-bugs.md](docs/lean-svm-bugs.md) and run by `scripts/lean-svm-bugs.sh`; not reported upstream.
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
- The market program is only the market and its status: no trading, no positions, no tokens. Of the engine, only
  its account, the traders' accounts and the instructions that create them are on chain (`EngineProgram.lean`); deposits, withdrawals,
  trades, liquidations and token transfers are not. With no trading the players' net position is zero, so the
  on-chain price is the bleed times the opening level; the stored slope is not read.
- Nothing proves that `build/soon.so` does what `Program.lean` says (see the section above). When `lsk prove`
  does pass, it proves the build against the kit's Lean semantics of sBPF, which are tested against Agave and
  not proven equal to it, and it says nothing about compute limits or memory faults.
- `EngineProgram.lean`: the theorems are about the Lean source; its build is tested, not proven (`lsk prove` is
  run for `Program.lean` only). They assume that the loader places accounts without overlap and not at the very end
  of memory. They speak of one instruction at a time: nothing proves that the traders' accounts that exist are
  exactly as many as the engine has counted, or that their balances add up to its totals over a whole history.
  The accounts must exist already (allocated, owned by the program, 128 zero bytes), and whoever signs first
  becomes a trader's account's owner: allocate and add in one transaction. An account cannot be closed yet, so its
  rent cannot be taken back. Nothing stops a market from having more than one engine, or an engine from being
  made for a market of some other program: the engine stores which program owned the market, and a reader must
  check it. "Live" is the market's stored status: a market whose price has fallen to 0.5 takes new accounts
  until someone calls `fade`.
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
- The house is the mint: each table's LP is created with 1,000,000 play USDC and what it ends with is
  burned. `Conserved` accounts for that; nothing limits how much the house can lose.
- `takeOver` (`Soon/Table.lean`) is not from Percolator: a liquidated position moves to the house LP at the
  price it is liquidated at.
- `closeAt` (`Soon/Table.lean`) is not from Percolator: it is `liquidate`'s close-out without the margin test. A profit it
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
    scripts/axioms.sh        # the axioms of every theorem named in PROOFS.md; fails on any but the three standard ones
    scripts/perp-test.sh     # builds soon-perp and replays the scripted games in tests/perp/
    scripts/limbs-test.sh    # compiles LimbsProgram.lean with lean-svm and compares it with Rust's u128 in LiteSVM
    (cd server && npm test)  # the game server end to end against the binary (Node 22.18+)
    (cd server && npm run fuzz)  # random players through the real binary, every check after every step; --seed, --steps, --runs
    (cd server && npm run bots)  # what a no-skill strategy earns; if it multiplies its money, the rules are broken
    scripts/engine-test.sh   # compiles EngineProgram.lean and runs its 100 checks in LiteSVM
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
