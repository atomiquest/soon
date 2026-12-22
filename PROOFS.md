# What is proven

S👀N's rules are written in Lean 4, and some facts about them are proven and checked by Lean. This page lists
those facts in plain words, says what is **not** proven, and shows how to check all of it yourself in a few
minutes.

Three things to know before reading the tables.

- **A theorem is about the rules as written**, the Lean definitions in `Soon/`. The game's engine, the
  `soon-perp` program, is compiled from those same definitions. The web server and the page are ordinary
  TypeScript around it and are not proven.
- **Most theorems have conditions.** They are stated in the row. A sentence here is meant to say no more than
  the Lean statement does; if you find one that does, that is a bug in this page.
- **Every market has a half-life above zero.** The engine refuses to open one without. Several theorems about
  time need it; it is not repeated in each row.
- **It is play money, v0 research code, not audited.** Nothing here says the design would hold with real
  funds.

Names are Lean names. A row with several names has one sentence for the group. `scripts/axioms.sh` reads the
names from these tables and checks each one.

## The theorems the live game rests on

### 1. Play money is accounted for

| Theorem | File | What it means for a player |
|---|---|---|
| `empty_conserved`, `addPlayer_conserved`, `openTable_conserved`, `syncG_conserved`, `fund_conserved`, `defund_conserved`, `cashOut_conserved`, `tradeG_conserved`, `liquidateG_conserved`, `liquidateFloorG_conserved`, `settleTable_conserved`, `ruleG_conserved`, `fadeG_conserved`, `voidTable_conserved`, `seasonReset_conserved` | `Soon/RumorGame.lean` | The game keeps one ledger: all wallets, plus the money held in every market, plus everything destroyed, equals everything created. It holds for the empty game, and every operation that goes through keeps it: a new player, a new market, bringing a market up to date, moving money into or out of a market, a trade, a liquidation, a ruling, a fade, a removal, a new season. Play money **is** created and destroyed: 10,000 for a new player, 250 for the spotter and a million for the house at each new market, and, when a market is settled, the difference between what it pays out and what it held. The theorems say every such amount is counted. They do not say there is none. |
| `withdraw_le_capital` | `Soon/Engine.lean` | Money taken out of a market comes out of that player's own capital there and is never more than it, and the market's holdings fall by exactly that amount. |
| `closeAt_flat`, `payout_eq_equity`, `payAll_sum` | `Soon/Table.lean` | When a position is closed the account is left with no position and no debt, so what it is worth no longer depends on the price. Such an account is paid exactly what it is worth. Paying a list of amounts raises the wallets by exactly their total. |
| `settle_once` | `Soon/RumorGame.lean` | A market that has been settled refuses every further settlement: it cannot be ruled, faded, removed or paid out a second time. |
| `ruleG_live` | `Soon/RumorGame.lean` | Only a live market can be ruled real. One that has faded, or was already ruled, is refused. |

### 2. Each market's books balance

"Balance" here means: what the market holds, plus the losses it has written off, is exactly what all its
accounts, the house's included, are worth at one given index.

| Theorem | File | What it means for a player |
|---|---|---|
| `tradeCost_inv` | `Soon/RumorGame.lean` | If a market's books balance at its mark before a trade, they balance at its mark after it, whatever was paid: what the player gains against the mark is exactly what the house loses. |
| `tradeG_inv`, `liquidateG_inv`, `liquidateFloorG_inv` | `Soon/RumorGameProofs.lean` | The same for a whole trade and for a whole liquidation as the game does them, at the floor or away from it, and neither changes the market's line, mark or status. |
| `freshEngine_inv`, `addAccount_inv`, `closeAt_inv`, `closeAll_inv`, `realize_inv` | `Soon/Table.lean` | A new market's books balance at every index. Seating a new player keeps them balanced. Closing one position, or every position, at an index keeps them balanced at that index: a loss an account cannot pay is written off and recorded, not taken from another account. Turning a closed position's profit into capital keeps them balanced. |
| `fundTable_inv` | `Soon/RumorGame.lean` | Putting money into a market keeps its books balanced. |
| `deposit_inv`, `withdraw_inv` | `Soon/Engine.lean` | The engine's deposit and withdrawal, which the two rows above and taking money out are built on, keep the books balanced. |
| `tradeG_net`, `liquidateG_net`, `liquidateFloorG_net` | `Soon/RumorGameProofs.lean` | A trade changes the net position the price is read from by exactly its size. A liquidation leaves the seat with no position and lowers that net position by exactly the part of the position that was sold: all of it away from the floor, and at the floor only what the floor lets through. |

### 3. What a trade and a liquidation cost

| Theorem | File | What it means for a player |
|---|---|---|
| `tradeG_charges`, `tradeG_equity` | `Soon/RumorGameProofs.lean` | When a trade goes through, the player's account changes by the size traded and by exactly this much value: what the new units are worth at the mark, less the line's charge (the area under the price line, rounded up, plus the 0.5% fee). The house's account changes by the exact opposite. No other account changes, and neither does the market's line, mark or status. |
| `liquidateG_charges`, `liquidateG_equity`, `liquidateFloorG_plain` | `Soon/RumorGameProofs.lean` | Away from the floor (section 10), a liquidation is that same sale and nothing more: the whole position is sold to the house along the line for exactly what the player would have got by selling it at that moment, fee included, and then the seat is closed. Only a seat that is long is ever liquidated, never the house's account. |
| `liquidateFloorG_equity` | `Soon/RumorGameProofs.lean` | At the floor, a liquidated long is paid exactly what a player would get for selling the part of its position the floor lets through, and nothing for the rest. The whole position goes to the house, whose account gains its mark value less that payment: the units taken over without a sale cost the house nothing. It is the liquidated long that pays. |
| `tradeG_allowed` | `Soon/RumorGameProofs.lean` | After a trade the players' net position is still on the line: the level it gives is between 0 and 99. |
| `cost_split` | `Soon/RumorProofs.lean` | Splitting a trade into two pieces at the same moment never costs less, before the fee, than doing it in one. |
| `round_trip` | `Soon/RumorProofs.lean` | Buy, and sell the same amount back at once or later, with nobody else trading in between: you get back no more than you paid, even before the fee. (Bought where the line is not below zero.) |
| `fee_nonneg_pay`, `fee_pos` | `Soon/RumorProofs.lean` | The fee is never negative, and any trade whose cost is not zero carries a fee of at least one millionth. |
| `live_buy_costs` | `Soon/RumorProofs.lean` | In a market that is still live after being brought up to date, every purchase costs more than zero and carries a fee. |
| `syncG_live`, `syncG_live_buy_costs` | `Soon/RumorGameProofs.lean` | The same in the game's terms: after a market is brought up to date and is still live, its price is above 0.5 and every purchase there costs more than zero and carries a fee. |

### 4. Trading alone cannot take money from the house

| Theorem | File | What it means for a player |
|---|---|---|
| `no_extraction` | `Soon/RumorProofs.lean` | Take all the players of one market together. If they start with no position, are never net short after any trade, stay on the line, trade in time order, and end with no position, then what they paid in total, fees included, is at least zero: together they got back no more than they put in. **Conditions that matter:** it is about the players as a group, so one player can still win what another loses; it says nothing once the group is net short at any point; there is no ruling in it (a ruling pays longs at 100, and that is the point of the game); and it is about the price line, not about what a fade or a removal pays. |
| `paid_nonneg`, `fees_le_paid` | `Soon/RumorProofs.lean` | The same without ending flat: under those conditions the players have, at every point, paid in at least zero, and at least the fees they were charged. |
| `no_extraction_strict`, `no_extraction_live` | `Soon/RumorProofs.lean` | If, under those conditions, the first trade is a purchase in a live market whose line opens above zero, the total paid is more than zero: the fee on that purchase never comes back. |

### 5. The price

| Theorem | File | What it means for a player |
|---|---|---|
| `bleed_zero`, `bleed_at_halvings`, `bleed_antitone`, `bleed_le_unit` | `Soon/RumorProofs.lean` | The bleed, the share of the line that is left, is one when a market opens, is exactly one half, one quarter and so on after each whole half-life (rounded down to a millionth), is never above one and never goes up. |
| `price_antitone` | `Soon/RumorProofs.lean` | With the players' net position unchanged, the price never rises as time passes. |
| `price_mono` | `Soon/RumorProofs.lean` | At one moment, a larger net long position never gives a lower price: buying never lowers the price and selling never raises it. |
| `price_le`, `price_lt_top` | `Soon/RumorProofs.lean` | While the players' net position is on the line, the price is at most 99. Trading can never take it to 100; only a ruling settles at 100. |
| `touch_live_price`, `touch_live_bleed_floor` | `Soon/RumorProofs.lean` | A market that is still live after being brought up to date has a price above 0.5. With the net position on the line, more than 0.00505 of the line is then left, so the bleed never reaches zero in a live market. |

### 6. Shorts

| Theorem | File | What it means for a player |
|---|---|---|
| `covered_everywhere` | `Soon/RumorProofs.lean` | An account that is short, or holds nothing, and would be worth at least zero at an index of 100, is worth at least zero at every index from 0 to 100. The game tests exactly that whenever a short is opened or made larger and whenever money is taken out of its seat. **Not proven:** that every short seat still passes the test after every later operation (a trade that only makes a short smaller is not tested again). |

### 7. Longs and the margin rule

| Theorem | File | What it means for a player |
|---|---|---|
| `exitGap_exact` | `Soon/RumorGame.lean` | The exit gap is what it claims to be: selling a whole position along the line fetches less than "the top price times the size" by exactly half the slope times the size squared, before the bleed and the rounding. |
| `sale_proceeds`, `sale_proceeds_nonneg` | `Soon/RumorGameProofs.lean` | Selling a number of units along the line fetches, before the fee, at least the price times that number, less the exit gap, with every rounding counted; and a sale that stays on the line fetches at least zero. |
| `long_sale_equity` | `Soon/RumorGameProofs.lean` | A long that passes the margin test at some index, and sells everything along the line at that same moment, is left with at least its margin, less the fee on the sale, less the lag: how much more that index values the position than the price does. |
| `long_sale_floor` | `Soon/RumorGameProofs.lean` | With a margin of 0.5% or more (the game's are 16.67% and 33.34%) the margin covers the fee: such a long, sold at that same moment by a sale that stays on the line, owes at most the lag. |
| `long_sale_no_debt`, `checked_long_no_debt` | `Soon/RumorGameProofs.lean` | A long that passes the test a trade makes (at the lower of the mark and the price), and sells everything at that same moment, does not end in debt; as the game books the sale, by at most one millionth of rounding. **It is about that moment only.** The price can fall afterwards. |

### 8. The mark and a market's status

| Theorem | File | What it means for a player |
|---|---|---|
| `follow_step`, `follow_between`, `follow_reaches` | `Soon/RumorProofs.lean` | Each time a market is brought up to date, the mark moves toward the price by at most its step (about one point for each minute that has passed), never past the price, and lands on the price when it is within a step. One large trade cannot move the mark further than that. |
| `touch_mark_lt_top` | `Soon/RumorProofs.lean` | While a market is live its mark stays below 100, if it was below 100 and the net position is on the line. |
| `touch_not_live`, `touch_status` | `Soon/RumorProofs.lean` | Bringing a market up to date changes nothing once it is no longer live, and never makes it live again. |
| `ruleReal_settles`, `settleAt_none_iff` | `Soon/RumorProofs.lean` | A market ruled real settles at 100. A market has a settlement price exactly when it is no longer live. |

### 9. Claims, bonds and disputes

| Theorem | File | What it means for a player |
|---|---|---|
| `empty_ok`, `lift_conserved`, `openMarket_conserved`, `claim_conserved`, `dispute_conserved`, `uphold_conserved`, `expire_conserved`, `reject_conserved`, `refund_conserved`, `seasonReset_ok` | `Soon/Court.lean` | The ledger of section 1 still holds through every step of a claim: posting a bond, disputing, a claim that stands, one that is rejected, bonds going back. A bond is counted as destroyed when it is posted and as created again when it is paid out. |
| `lift_balanced`, `openMarket_balanced`, `claim_balanced`, `dispute_balanced`, `uphold_balanced`, `expire_balanced`, `reject_balanced`, `refund_balanced`, `owed_le_held` | `Soon/Court.lean` | What the court records as owed back is, after every step, exactly the bonds of the claims still open: 500 for a claim, 1,000 once it is disputed. |
| `uphold_pays` | `Soon/Court.lean` | When a claim stands, the market is ruled real and the claimant is paid exactly the bonds held for that claim plus the finder's 250. |

### 10. The floor under the shorts

The floor is at an index of 2.0. A sale is "under the floor" when it leaves the net position the price is read
from below zero and the price under 2.0. The game refuses such a trade.

| Theorem | File | What it means for a player |
|---|---|---|
| `selling_cannot_fade` | `Soon/RumorGameProofs.lean` | Take a live market at one moment whose price is above 0.5 and whose price at a net position of zero is above 0.5. Then no sequence of accepted trades and liquidations at that moment, by any players, in any order, makes the market fade: it is still live when it is next brought up to date at that moment. **It is about one moment.** Over time the bleed lowers every price, and a market the shorts hold at the floor fades about two half-lives later. |
| `selling_cannot_fade_of_net_nonneg` | `Soon/RumorGameProofs.lean` | The same when the net position is zero or above: then the price at a net position of zero being above 0.5 is the only condition. |
| `tradeG_floor`, `floor_never_stops_a_close` | `Soon/RumorGameProofs.lean` | No trade that goes through is under the floor. And the floor never refuses a sale that leaves the net position at zero or above. That is about the book as a whole: while the net position is below zero at the floor, a long's sale is refused like any other until somebody buys. |
| `floor_keeps_above`, `close_not_underFloor`, `buy_not_underFloor`, `shortFloor_above_faded` | `Soon/RumorProofs.lean` | The same facts on the price line alone: a sale that is not under the floor cannot take a price above 0.5 down to 0.5 when the price at a net position of zero is above 0.5; a sale that leaves the net position at zero or above, and any purchase, are never under the floor; the floor (2.0) is above the level a market fades at (0.5). |
| `sellable_ok`, `sellable_of_not_under`, `sellable_bounds` | `Soon/RumorProofs.lean` | The part of a position that a liquidation sells is never under the floor, is all of the position when selling all of it would not be under the floor, and is never less than nothing or more than the position. **Not proven:** that it is the most the floor allows (evaluated examples show it exact to a millionth of a unit). |

### 11. The tick, and a ruling

A tick is the timer's step: every market is brought to the present moment, longs under their maintenance
margin are liquidated, and markets that have faded are settled. Since issue 177 the order of those steps is
part of the proven rules (`Soon/Tick.lean`), not of the program around them.

| Theorem | File | What it means for a player |
|---|---|---|
| `tick_live_above_half` | `Soon/Tick.lean` | After a tick, every market that is still live has its price above 0.5. A market whose price a liquidation took to 0.5 or under in that tick has faded and been settled in the same tick; it does not stay open, refusing trades, until the next one. |
| `prepG_live`, `tickMarket_live` | `Soon/Tick.lean` | The same for one market: once it has been brought to the present moment and its liquidations are done, it is either no longer live or its price is above 0.5. |
| `sweepG_flat`, `sweepG_spec` | `Soon/Tick.lean` | When a live market's longs are looked at, every long that is under its maintenance margin at the mark is liquidated: it has no position afterwards. Every other seat is left exactly as it was, and no long under its margin is left. |
| `prepG_margined` | `Soon/Tick.lean` | In a market that has been brought to the present moment and is still live, every long holds its maintenance margin. That is the state a ruling is applied to. |
| `ruleAt_margined`, `tickMarket_upheld_margined` | `Soon/Tick.lean` | A ruling of "real", by the moderator or by an unchallenged call whose six hours have passed, is made on the market in that state. So a long that was under its maintenance margin at the moment of the ruling was liquidated first, and is not paid at 100. **What "under its margin" means here:** failing the liquidation test at the mark, at that moment. A long that passes the test is paid at 100 however close it was. |
| `touch_mark_idle`, `liquidateFloorG_none` | `Soon/Tick.lean` | Bringing a market to a moment it was already brought to does not move its mark, so looking at the price a second time in a tick costs nobody anything. And the only thing that stops the liquidation of a long seat in a live market is that the seat passes the margin test. |
| `tickMarket_conserved`, `tickAll_conserved`, `ruleAt_conserved`, `prepG_conserved`, `sweepG_conserved` | `Soon/Tick.lean` | The ledger of section 1 holds through a whole tick and through a ruling made this way. |
| `tickMarket_balanced`, `tickAll_balanced`, `ruleAt_balanced` | `Soon/Tick.lean` | And the court still holds exactly the bonds of the open claims (section 9). |

## What is not proven

- **That anyone is right.** Whether a post "turned out real" is decided by people: a player's claim, a
  dispute, the moderator. The theorems say what happens to the money once a ruling is made. They say nothing
  about the ruling being correct, and the moderator learns it first.
- **The web server and the page.** `server/` and the page are TypeScript: tested (`npm test`), not proven.
  Sign-up, who may list a post, the opening level, the event log and what the page shows are all outside Lean.
  The server asks the engine for every price, balance and payout and computes none itself; that, too, is
  tested, not proven.
- **That the running program matches the Lean source.** The `soon-perp` binary is produced from the proven
  definitions by Lean's own compiler, and nothing here proves that compiler correct. The part of the binary
  that reads commands and prints replies (`SoonPerp.lean`) is tested by `scripts/perp-test.sh`, not proven. The
  binary reports in every reply whether the ledger of section 1 holds, computed from its state.
- **The on-chain program's bytecode.** `Program.lean` (a market and its status on Solana, no trading; not used
  by the live game) has theorems about its source, listed in `README.md`. That the compiled bytecode matches
  that source is **not** proven: `lsk prove` prints `bytecode: NOT PROVEN`, with 167 goals open. The build is
  tested with LiteSVM.
- **The whole game as one run.** The theorems above are about one operation at a time, or, for
  `no_extraction`, about a list of trades on the price line. There is no single theorem that follows a market
  from opening to settlement through every kind of operation. In particular nothing is proven about what a
  fade, a removal or a written-off loss pays out against the line.
- **Books that balance after the mark moves.** Section 2 is "balanced before, balanced after" at one mark.
  Each account's value is rounded by itself, so when the mark moves a market's books can be off by a few
  millionths per account. The binary reports that number (`drift`); it is watched by the tests, not bounded by
  a theorem.
- **When a tick runs.** The order of a tick's steps is proven (section 11), and so is a ruling's. When ticks
  happen is not part of the rules: the server's timer runs one every five minutes, and if the host sleeps
  nothing is liquidated and nothing fades until it wakes. The server also still ticks once more after a tick
  that liquidated someone, and ticks before a moderator's ruling (`server/src/perpgame.ts`, with two tests).
  Those were the fix while the engine had the order wrong; now they are only a second lock on a door the
  engine closes itself.
- **A market's books across a tick.** Each liquidation in a tick keeps the market's books balanced at the
  mark (section 2). The step of a tick that moves the mark is the one nothing is proven about, as in the
  bullet above.
- **A long that cannot be liquidated yet can already owe.** Liquidation tests the margin at the mark, and the
  mark trails a falling price. An evaluated example at the end of `Soon/RumorGameProofs.lean` shows a seat that
  passes the test and would end 10.97 in debt if sold. The house absorbs that.
- **A faded market settles at the mark, not at the price.** The mark can still be far above the price that
  faded the market: an evaluated example in `Soon/RumorProofs.lean` fades a market at 0.5 and settles it at 15.
- **What a crowd of shorts can still do.** With the floor (section 10) they cannot close a market at one
  moment, by trades or through a liquidation. They can still sell any market down to 2.0 and hold it there,
  be paid by the bleed, bring the fade forward to about two half-lives, and keep longs from selling while the
  net position is below zero at the floor. None of that is ruled out by a theorem. `no_extraction` does not
  cover a crowd that is net short.
- **The units the house takes over at the floor.** The price goes on being read as if players held them, so
  "the net position the price is read from" can be above what the players actually hold. `no_extraction`'s
  "never net short" is about that net position. Nothing is proven about what those units do to the rest of a
  market's life.
- **Fixed-width arithmetic.** The game's engine computes with whole numbers of any size. The versions with
  64-bit and 128-bit numbers (`Soon/EngineFixed.lean`, `Soon/Limbs*.lean`, `Soon/EngineLimbs.lean`) have their
  own theorems, listed in `README.md`; the live game does not run them.
- **Lean itself, and the meaning of the words.** A checked proof rests on Lean's kernel and on the three
  standard axioms named below. And a theorem is only as good as its statement: whether "the ledger" and "the
  line" defined in `Soon/` are the right things to prove facts about is a matter of reading, not of proof.

## Check it yourself

You need `git` and Lean's installer, [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain` (Lean 4.36.0); elan downloads it on the first `lake` command. Nothing else is needed for the
proofs: no Rust, no Node, no Solana tools.

```sh
git clone https://github.com/atomiquest/soon
cd soon
lake build Soon          # checks every proof in Soon/
sh scripts/axioms.sh     # prints the axioms of every theorem in the tables above
```

**`lake build Soon`** compiles the library, and compiling a Lean file means checking every proof in it. If a
proof were wrong or missing, the build would fail or warn `declaration uses 'sorry'`. From a clean clone on
17 Dec 2026 (Windows 11, Lean already installed by elan) it took 31 seconds and printed, with the middle left
out here:

```
info: lean-solana-kit: materializing new dependency
info: lean-solana-kit: fetching revision '490190a5da8e195a93a172203863c15a6e5abf7f' from https://github.com/Lean-Client/lean-solana-kit
info: lean-solana-kit: checking out revision '490190a5da8e195a93a172203863c15a6e5abf7f'
info: lean-svm: materializing new dependency
info: lean-svm: fetching revision '0b534f9df7dbb53c39579a1c89f827b26ae20e42' from https://github.com/aeyakovenko/lean-svm
info: lean-svm: checking out revision '0b534f9df7dbb53c39579a1c89f827b26ae20e42'
✔ [2/28] Built Soon.Engine (6.5s)
✔ [4/28] Built Soon.Limbs (6.7s)
...
✔ [22/28] Built Soon.RumorGameProofs (3.4s)
✔ [24/28] Built Soon.Tick (1.7s)
✔ [26/28] Built Soon (694ms)
Build completed successfully (28 jobs).
```

The `info:` lines fetch the on-chain toolkit the repository also uses; the game's proofs import nothing from
it. On a machine without Lean, elan first downloads the toolchain (a few hundred megabytes), once.

**`sh scripts/axioms.sh`** asks Lean, for each theorem named on this page, which axioms its proof rests on. It
took 3 seconds and printed 130 lines and a verdict; some of them:

```
'Soon.Court.claim_balanced' depends on axioms: [propext, Quot.sound]
'Soon.Court.claim_conserved' depends on axioms: [propext, Quot.sound]
'Soon.Court.dispute_balanced' depends on axioms: [propext, Quot.sound]
...
'Soon.Rumor.covered_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Soon.Rumor.no_extraction' depends on axioms: [propext, Quot.sound]
'Soon.RumorGame.selling_cannot_fade' depends on axioms: [propext, Quot.sound]
'Soon.RumorGame.tradeG_charges' depends on axioms: [propext]
'Soon.RumorGame.tradeG_conserved' depends on axioms: [propext, Quot.sound]
'Soon.Tick.ruleAt_margined' depends on axioms: [propext, Quot.sound]
'Soon.Tick.tick_live_above_half' depends on axioms: [propext, Classical.choice, Quot.sound]
...
'Soon.withdraw_inv' depends on axioms: [propext, Quot.sound]
'Soon.withdraw_le_capital' depends on axioms: [propext, Quot.sound]

ok   130 theorems named in PROOFS.md; none rests on anything but propext, Classical.choice, Quot.sound
```

It fails if a name on this page does not exist, or if any theorem rests on anything else. `propext`,
`Classical.choice` and `Quot.sound` are the three standard axioms of Lean, the ones its own library uses. A
proof with a hole in it would show `sorryAx` in its list. A proof that trusted compiled code instead of the
kernel (`native_decide`) would show `Lean.ofReduceBool`. Neither word appears anywhere in `Soon/`:

```sh
grep -rnE '\bsorry\b|native_decide|^axiom ' Soon/     # prints nothing
```

**One theorem by hand.** Put this in a file `check.lean` in the clone:

```lean
import Soon
#check @Soon.Rumor.no_extraction
#print axioms Soon.Rumor.no_extraction
```

and run `lake env lean check.lean`. `#check` prints the statement exactly as Lean holds it, so you can compare
it with the sentence in the table; `#print axioms` prints:

```
'Soon.Rumor.no_extraction' depends on axioms: [propext, Quot.sound]
```

**Read a statement.** Every theorem is in the file its row names, under its own name, with a comment above it.
The statement is the part between `theorem name` and `:=`. The definitions it talks about (`Conserved`, `run`,
`price`, `covered`) are in `Soon/RumorGame.lean` and `Soon/Rumor.lean`, a few lines each.

The same two commands run on every change to the proofs or to this page (`.github/workflows/proofs.yml`).
