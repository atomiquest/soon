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
| `SoonPerp.lean` | The `soon-perp` binary ([docs/perp-protocol.md](docs/perp-protocol.md)). | `scripts/perp-test.sh`: a 46-reply scripted game, its key numbers recomputed independently |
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

Everything below this section describes the **heat game** that came before. Its Lean files, binary and server
(`npm run start:heat`) are still in the repository and still pass their tests, but the site no longer runs it.

## What is here (the heat game and the engine)

| File | What it is | Checked how |
|---|---|---|
| `Soon/Engine.lean` | The risk engine: a Lean port of the core of [Percolator](https://github.com/aeyakovenko/percolator). Deposit, withdraw, mark-to-oracle settlement, trades against an LP, liquidation at the oracle. | 9 theorems, checked by Lean |
| `Soon/EngineFixed.lean` | The same engine on Percolator's widths: `u64` prices, `u128` capital, `i128` PnL and positions, with its bounds on price, position, vault and margin. A value that does not fit is an error, never a wrapped number. | 29 theorems, checked by Lean |
| `Soon/Limbs.lean` | 128-bit arithmetic on two 64-bit words, the form lean-svm can compile. So far: unsigned add and subtract with overflow reported, compare, min; signed (two's complement) add, subtract, negate, sign test, compare, absolute value; multiply, divide by 1,000,000 and the mark PnL. | 55 theorems, checked by Lean; and `LimbsProgram.lean`, a test program that runs them, compared with Rust's `u128` and `i128` in LiteSVM on 7,201 cases per operation (`scripts/limbs-test.sh`) |
| `Soon/Heat.lean` | Heat market rules: init (once), post, confirm (×2), deny (÷5), delist, the status words the chain stores, and the leverage caps (5x, 2x for the first hour). | 9 theorems, checked by Lean |
| `Soon/Lite.lean` | The rules of S👀N lite, the play-money game ([docs/lite-v1.md](docs/lite-v1.md)): heat from a post's counters, the 12-hour market, the house quote, trading and closing against the engine, the spotter bonus and the season reset. | 39 theorems, checked by Lean |
| `Soon/Game.lean` | The whole game: a wallet per player, one engine per market, moving money in and out, liquidation by house takeover, closing a market and paying out, season reset. | 35 theorems, checked by Lean |
| `SoonEngine.lean` | `soon-engine`: the game as a process. One JSON command per line in, one JSON reply per line out. It only calls the functions in `Soon/`. | Tested: a scripted game in `tests/engine/` (48 replies), run by `scripts/engine-test.sh` |
| `server/` | The lite game server (TypeScript, no dependencies): stub sign-in, HTTP API, fake posts with made-up engagement, a timer that feeds readings, the submission rules, an event log it replays on restart. It passes engine numbers through and computes none. | Tested: one end-to-end test against the real binary (`npm test` in `server/`) |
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

### What the lite proofs say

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

### What the game proofs say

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

### What is not proven or not built

- The balance sheet across a heat *move* for accounts settled at different marks. Division truncates, so this is
  off by dust; Percolator bounds it with `MAX_ROUNDING_SLACK`. Not ported.
- From Percolator, not ported: funding, PnL warmup, ADL/socialization, the keeper crank, fees and the insurance
  waterfall, risk-reduction mode, the matcher interface. `Soon/Engine.lean` uses unbounded `Nat`/`Int`, so it
  is a model: it is not the code that runs on chain.
- `Soon/EngineFixed.lean` is not that code yet either. It fixes the widths and when an operation must refuse,
  but it holds a 128-bit value as one `BitVec 128` and checks range on the true number. lean-svm compiles
  64-bit words only. `Soon/Limbs.lean` is that arithmetic on two words, and it is unfinished: unsigned and
  signed add, subtract, compare, absolute value and the mark PnL are done; the margin
  comparison and the engine operations on limbs are not (issue #32). Until they are, nothing ties
  `Soon/Limbs.lean` to `Soon/EngineFixed.lean`. The engine's accounts are still a Lean list, and nothing uses
  the fixed-width engine: the lite game runs on the unbounded one.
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
- No playable game yet. `docs/lite-v1.md` is the plan for the first one (play money, off chain). Its rules are
  in `Soon/Lite.lean` and `Soon/Game.lean` and run in the `soon-engine` binary, and `server/` plays them over
  HTTP, with a web app at `/` (`server/public/index.html`). Until an X token and a judge key are set, the only
  posts are six made-up ones.
- The X source (`server/src/xsource.ts`) has never been run against the real API. It is written from X's
  documentation for `GET /2/tweets/{id}` and tested against responses of that documented shape, with no network.
  It reads through the official API only, counts every read against a daily budget, and gives no reading on any
  error or rate limit. The first real run needs `SOON_X_BEARER` and may show differences.
- Real posts are one piece away. The server takes posts from "sources" (`server/src/sources.ts`); the test posts
  are one, and X will be another, needing only `lookup` (the post behind a link) and `counters`. Everything
  after that is built and tested with a stand-in source: the follower minimum, top-level only, the 2-hour age
  limit, one market per post, 20 live, 3 submissions an hour, the account blocklist, the judge, and readings
  that are skipped, not invented, when a post cannot be read. The link box in the web app appears only when a
  real source and a judge are both connected.
- The judge (`server/src/judge.ts`) is built but has never been run against a real model: there is no key here.
  Its tests use a stand-in model and check the plumbing (the post is passed only as data, a malformed answer or
  a failing model is a refusal). How well a real model follows the instructions, including on the injection
  attempts in the 34-post test set, is unmeasured; `npm run judge:eval` in `server/` measures it. No game path
  calls it with real input yet: test posts carry fixed verdicts, and there is no source of real posts. Admin
  override of a verdict is not built.
- The event log stores what a replay needs (which post, its counters at each reading, the verdict's score) and
  not the post's text.
- The web app is one page of plain JavaScript, checked by hand in a browser at desktop and phone width; it has
  no automated test beyond "the page is served". It shows what the server sends and does one calculation: the
  position size to ask for from an amount and a leverage, which the engine then accepts or refuses.
- `server/` is tested, not proven. Sign-in is a stub (a name gets a token, nothing is verified). The judge is a
  stand-in with a fixed verdict per fake post. An admin can remove a live market (`voidTable`): it settles at
  the heat of that moment, so players get what their seats are worth then, not what they put in. The 2-hour
  age limit and the follower check do not apply to fake posts.
- `SoonEngine.lean` is tested, not proven: parsing, printing, the liquidation sweep and the leaderboard order.
  It has no clock and no storage: the server supplies `now` and replays accepted commands to restore a game.
- Lite, margin is isolated per market: a player moves money from a wallet into a market and gets it back when
  the market closes (or earlier, free capital only). There is no shared margin across markets.
- Lite, heat is still predictable: it measures growth over the last 6 hours, so it climbs for hours while that
  window fills. A bot that goes long the moment a market opens and holds 6 hours turns 10,250 into about 24,000
  on the slow-burn test post and 84,000 on the spike (before the opening-heat and price-impact changes it was
  9 to 22 million). The price impact lets competing players take that edge from each other; it does not remove
  it for the first one. The fix is to measure pace, not accumulated growth; that is a change to the formula
  and its proofs, tracked as its own issue.
- Lite, the house is the mint: each table's LP is created with 1,000,000 play USDC and what it ends with is
  burned. `Conserved` accounts for that; nothing limits how much the house can lose.
- Lite, `takeOver` is not from Percolator: a liquidated position moves to the house LP at the current heat.
  `Soon/Lite.lean`'s `paySpotter` and `seasonReset` (engine-level) are not used by the game, which pays the
  bonus into the wallet and resets wallets.
- Lite, a market's heat measures growth over the last 6 hours, so a post that has gone quiet ends at the 1.0
  floor. Markets were shortened from 48 to 12 hours for this reason; over 12 hours the test posts close between
  40% and 100% of their peak. Whether that makes a good game is untested with real players.
- Lite, rules not in Lean yet: who may be posted about (100,000 followers, the blocklist), the judge that
  decides whether a post is a rumor or vague, one market per post, at most 20 live markets, a post under 2
  hours old, 3 submissions per player per hour, when a season ends and the leaderboard order,
  and a maintenance margin number (the plan names none). `paySpotter` pays the bonus; nothing in Lean stops
  it being paid twice for one market or for a post that did not open one.
- Lite, `closeAt` is not from Percolator: it is `liquidate`'s close-out without the margin test. A profit it
  realizes stays in `pnl`; the game's `realize` moves it to capital when a player cashes out. Percolator
  releases profit gradually (warmup) to blunt manipulation; that is not ported, so a player can take a profit
  out at once. Fine for play money, not for real money.
- Lite, heat is only as right as its readings: the proofs say nothing about what X returns, and nothing proves
  that readings arrive every 30 minutes.
- Nothing computes the heat index yet. `docs/heat-index.md` is a draft specification of it (formula, listing,
  settlement, oracle trust, data access); none of it is built, and the on-chain changes it needs are listed there.

## Build

Needs Lean 4.36.0 (elan), Rust for tests, and a clone of lean-solana-kit for `lsk`.

    lake build          # checks every proof
    scripts/engine-test.sh   # builds soon-engine and replays the scripted game in tests/engine/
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

The heat game (below) is `lake build soon-engine` and `npm run start:heat`:

    lake build soon-engine
    cd server && SOON_SPEED=90 npm run start:heat

On Windows, in PowerShell (the binary is `.lake\build\bin\soon-engine.exe`; the server finds it):

    lake build soon-engine
    cd server
    $env:SOON_SPEED = "90"; npm start

Stop the server before rebuilding: Windows will not replace `soon-engine.exe` while it runs, and `lake build`
fails with "operation not permitted (error code: 4048)". `scripts/engine-test.sh` and `lsk` are shell scripts:
on Windows run them from Git Bash.

Then open `http://localhost:8787`: pick a name, submit one of the test posts, put money in and go long or
short. Open it in a second browser profile to play against someone. The same actions are available as an API:
`POST /api/signup {"name"}` gives a token; `GET /api/state`; `POST /api/submit {"post"}`,
`/api/fund {"market","amount"}`, `/api/trade {"market","size"}` with `Authorization: Bearer <token>`. Amounts
and sizes are whole millionths.
It is play money and the engagement data is made up (`server/src/fixtures.ts` says which totals were observed).

## Running it for other people

- **Notices.** Each player sees what happened to them while they were away: liquidated, a market closed or was
  removed. Notices are rebuilt from the saved game on restart.
- **Seasons.** A season is one week of game time. When the week is up no new market opens; once the last
  market has closed, the season ends by itself: the top three are recorded and shown, everyone goes back to
  10,000, and the next season starts. An admin can also end a season early when no market is live.
- **Posts added by players (on by default).** No API and no keys: a player pastes a link to a post on X, types
  in its replies, reposts and quotes and how many minutes old it is, and confirms it is from a big public
  account. Any player can update the numbers later; a counter never goes down; the last updater's name is
  shown. Everything is the players' word, so wrong numbers are handled by people: an admin removes the market
  or blocks the account. The follower count cannot be checked this way. Run in real time (`SOON_SPEED=1`).
  Turn it off with `SOON_OWN_POSTS=0`.
- **The moderator adds posts directly.** On the `#admin` page, "Add a post yourself" takes a link, the
  numbers, the age and optionally the text, and opens the market at once. No API, no cost, no queue. These
  markets are opened by a house player (`S👀N`) that nobody can sign up as and that is left off the
  leaderboard, so no player gets a spotter bonus for them.
- **A moderator approves them and enters the numbers (on whenever `SOON_ADMIN` is set).** A player sends
  only the link, and optionally the post's text. It waits in a queue on the `#admin` page. The moderator
  opens the post, enters its replies and reposts (quotes if shown), and approves or rejects it; the market opens
  only on approval, and the player who sent it gets the spotter bonus. Afterwards only the moderator can
  update a market's numbers, from the same page. Players never enter numbers in this mode, so they cannot
  make them up; the price is that heat moves only when the moderator updates it. If the judge's key is set
  and the text was pasted, the queue shows the AI's opinion on how vague it is. That is advice: the AI reads
  the pasted text, it cannot open X or see the numbers. Off-limits topics are refused before they reach the
  queue. A post nobody decides on drops out after 6 hours. `SOON_MODERATE=0` goes back to players typing
  numbers with nobody approving.
- **Real posts.** Set `SOON_X_BEARER` (an X API bearer token; optionally `SOON_X_DAILY_READS`, default 2000)
  and the judge's `SOON_JUDGE_KEY`, `SOON_JUDGE_MODEL`, `SOON_JUDGE_API_VERSION`, and run at `SOON_SPEED=1`.
  The web app then shows a box to paste a link to a post. Neither the X source nor the judge has been run
  against the real services yet. Keep the keys in the environment; never commit them.
- **Admin.** Start the server with `SOON_ADMIN=<a long random key>`. Add `#admin` to the game's address and
  enter the key to remove a live market, block an account from being submitted, or end the season. The same
  actions are `POST /api/admin/remove`, `/api/admin/block` and `/api/admin/reset` with the key as the bearer
  token. Without `SOON_ADMIN` the admin routes are off. In a codespace a key is generated for each run and
  printed in the terminal.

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
