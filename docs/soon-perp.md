# S👀N as a perp: the SOON index

Status: built and running as the game since 15 Dec 2026 (`Soon/Rumor.lean`, `Soon/RumorGame.lean`, the
`soon-perp` binary, `server/src/perpgame.ts`, `server/public/perp.html`). It replaced the heat game described
in `lite-v1.md` and `heat-index.md`, which are kept for the record.

## Why the heat game is being dropped

Heat was built from a post's replies, reposts and quotes. Two things killed it:

- **It is predictable.** Engagement piles up while a post is young, so "add it early and go long" won almost
  every time. Changing heat to a pace (pull request 52) moved the easy money to the short side instead of
  removing it. There is no real disagreement to trade when everyone can guess the curve.
- **It needs a feed.** Reading the numbers needs X's paid API. Without it someone has to type them, and
  whoever types them decides the price.

What people actually argue about under a vague post is not its reply count. It is whether anything is behind
it. That question has no feed at all, and it does not need one.

## What other venues do when there is no outside price

- **Hyperliquid's hyperps** are perps on tokens that do not exist yet. They use no outside price: the
  reference is a moving average of the contract's own price, funding pulls toward that average, leverage is
  capped at 3x and margin is isolated. After a squeeze on one such market they capped how far the mark may
  run from its average. Source: [Hyperliquid's announcement](https://hyperliquid.medium.com/introducing-hyperps-layerzero-pre-launch-perps-b0421414fb66),
  [report on the later safeguards](https://www.coinglass.com/news/543426).
- **Everlasting options** (Paradigm, 2021) are options with no expiry. The holder pays a funding fee equal to
  the price minus what the option would pay if it were settled now. An option that would pay nothing today
  bleeds; that bleed is the price of waiting. Source: [the paper](https://www.paradigm.xyz/2021/05/everlasting-options).
- **Attention perps** (Noise) are perps on a mindshare index from a data provider. They work because someone
  sells that index. We have no such index; this is the road heat was on. Source: [The Block](https://www.theblock.co/post/389210/polymarket-to-let-users-wager-on-brand-popularity-and-public-opinion-in-kaito-ai-tie-up).
- **Event contracts** on the large venues stay fully collateralized, with no leverage, because a yes/no price
  can jump straight to its end value and a leveraged loser cannot pay. Source: [a survey of leverage on
  prediction markets](https://dimes.fi/blog/prediction-market-leverage-landscape).

S👀N takes one piece from each: no outside price (hyperps), no expiry and a bleed in place of a deadline
(everlasting options), and full collateral on the side that can be hit by a jump (event contracts).

## The game

Each market is one vague post and one number, the **SOON index**, from 0 to 100: the crowd's odds that what
the post hints at turns out real, soon.

- **Long ("soon")** gains when the index goes up. **Short ("nothing burger")** gains when it goes down.
- **The index bleeds.** Left alone it halves every half-life (one day for most posts; the moderator can pick
  three or seven days for hints about something further off). Only buying holds it up. This is the funding
  of the perp: longs pay it through the price, shorts and the house receive it. "Soon" has to actually be
  soon.
- **There is no deadline and no expiry.** A market lives until its index has faded below 0.5, then closes at
  that price. Nobody has to declare a nothing burger; it starves.
- **"It's real."** When the hinted thing happens, the moderator rules it real, with a link as evidence. The
  index jumps to 100 and everything settles there. When listing a post the moderator writes one line saying
  what will count as real. A post for which that line cannot be written is not listed.
- **Buying moves the price.** Price = bleed × (opening level + 0.008 × net units the players are long). The
  first buyers of a rumor that catches on can sell to the later ones.
- **Leverage is for longs, up to 3x.** A leveraged long is liquidated when the index has fallen by its
  margin. Bleed alone does that to a 3x long in 14 hours and to a 2x long in 24.
- **Shorts post the whole jump.** A short at 15 receives 15 and locks up 85. It can never be liquidated and
  never owes more than it locked. If the post starves it keeps the 15; if the post is real it loses the 85.
- **A floor under the shorts** (16 Dec, issues 133 and 152). A sale that would leave the players net short
  with the index under 2.0 is refused, and a liquidation sells only what that rule lets through. Neither can
  take a market to 0.5; see the last section.
- **Opening level.** A market opens at the share of past markets that turned out real, starting from 15.
- **Mark price.** Liquidations use a mark that follows the price but can only move so many points a minute,
  so one large trade cannot liquidate anyone by itself.

What stays: play money, 10,000 a season, one-week seasons, the leaderboard, the spotter bonus, the
moderator's queue, x.com links only, the off-limits topics. What goes: heat, counters, typing numbers, the
12-hour clock, the X API.

## Is there free money in it? (`node server/scripts/soon-perp-sim.mjs`)

A made-up world: 15% of posts turn out real, 1.5 days after posting on average; half-life one day; one unit
against the house; 200,000 markets per row.

| Opens at | Lazy long, 1x | Lazy long, 3x | Lazy short |
|---|---|---|---|
| 4 | +232% | +231% | −9.8% |
| 7.5 | +90% | +72% | −7.4% |
| **15** | **−1.4%** | **−18%** | **+0.1%** |
| 30 | −49% | −64% | +21% |

(Return on what was put in, averaged over all markets.)

- **Opened at the true hit rate, doing the same thing every time earns nothing** on either side. What is left
  is telling real hints from empty ones, and reading the crowd.
- **Opened wrong, one side has an edge.** That is why the opening level follows the record of past markets.
  In the first seasons there is little record, so expect it to be off.
- **Trading alone cannot take money from the house.** 200,000 random sequences of buys and sells by a group
  that is never net short and ends flat, with no ruling: the best result was exactly 0, by not trading. The
  same for one account trading beside a crowd that is already in. A group that is net short does collect the
  bleed from the house; that is the premium for carrying the jump, and it has posted the jump in full.
- **A hype wave pays the early and charges the late.** Twelve buyers over six hours take the index from 7.5
  to 16; it is back to 6.6 a day later. The first buyer turned 962 into 1,316; the last turned 1,310 into
  1,020.

What the simulation does not show: real players, a real hit rate, or how good a moderator's rulings are.

### The same check on the real engine (`npm run bots` in `server/`)

The table above came from a script written before any Lean. The same bots run through the `soon-perp` binary
(1,600 markets a row, 1,000 put in per market, same made-up world) give, as an average result per market:

| Opens at | Long 1x | Long 2x | Long 3x | Short |
|---|---|---|---|---|
| 8 | +81% | +59% | +57% | −7.5% |
| **15** | **+0.9%** | **−2.6%** | **+0.6%** | **−0.7%** |
| 30 | −49% | −46% | −37% | +20% |

At the true hit rate nothing lazy pays. (These are the numbers after the two fixes below.)

Running this found two things the script could not:

- **Liquidation paid too well.** A 3x long made 9% on average. Liquidation handed the position to the house
  at the mark, which pays the top price for every unit, more than any sale along the line gets. Liquidation
  now sells the position back along the line like any other sale (`liquidateG`), and the 9% is gone.
- **The mark flatters a big position.** The mark is the price of the last unit, not what the whole position
  would fetch. That shortfall, the **exit gap**, is half the slope times the size squared, times the bleed
  (`exitGap`, with `exitGap_exact` proving the identity); it does not depend on what anyone else holds. A
  long's margin, at opening and at liquidation, is now measured on its equity less its exit gap.

What is left of that second point is now settled by proof (`Soon/RumorGameProofs.lean`):

- **The fee is covered.** A long that passes the margin rule and is sold along the line keeps at least its
  margin less the fee and the mark's lag (`long_sale_equity`), and any margin of 0.5% or more covers the fee
  (`long_sale_floor`). Checked at or below the price, as opening a position and taking money out are, it owes
  nothing (`long_sale_no_debt`).
- **The mark's lag is the whole of what a seat can owe.** Liquidation checks at the mark, and the mark trails a
  falling price by design. A long at exactly maintenance owes once the mark is about a fifth above the price.
  The file has the example: mark 19, price 15.8, a 100-unit long that liquidation refuses and that already
  owes 10.97.

### Decision, 15 Dec 2026: liquidation stays at the slow mark

The alternative is to check liquidation at the lower of the mark and the price. Then a seat that cannot be
liquidated never owes, but one large sale by another player liquidates every leveraged long in that market on
the spot, and the seller can buy back cheaper. That is an exploit against other players. The lag's cost is a
small loss to the house, which mints play money, so nobody pays for it. The owner chose the slow mark.

This is not to be reopened as a bug. It would be the wrong choice with real funds: there the losses need an
insurance pool or the tighter rule.

## Weak points, stated plainly

- **The ruling can be anyone's call, with money behind it** (`Soon/Court.lean`, built 15 Dec). A player posts a
  link to the proof and a 500 bond. If nobody disputes within 6 hours the market settles at 100 and the caller
  gets the bond back plus 250. Anyone may dispute with the same bond; then the moderator decides and whoever
  was right takes both. The moderator can still rule at any time. What this does not solve: an undisputed
  false call stands if nobody is watching for six hours (the players short that market are told at once and
  lose everything if they let it stand), and a disputed call is still one moderator's judgment.
- **The moderator knows the ruling first.** A moderator who also plays can front-run their own ruling. For a
  play-money game among friends the fix is that the house account does not trade and rulings are logged with
  their evidence.
- **Shorts earn little.** 17% on what they lock up when right, everything when wrong. The excitement is on
  the long side; shorts are for fading a pump.
- **A slow hint needs a slow market.** A post about "January" listed with a one-day half-life is gone in a
  week. The half-life has to be chosen to fit, and a faded rumor can be listed again when a new post revives
  it.
- **It is play money against a house that mints.** The house takes the other side of the players' net
  position. None of this says the design would hold with real funds.

## Where Percolator and Lean come in

Percolator is a risk engine for perps in which users trade against LP accounts through a pluggable matcher,
positions are settled against a mark, liquidations close at the mark, and no sequence of operations lets
anyone take out more than is on the balance sheet. The Lean port of that core is `Soon/Engine.lean`, and
`Soon/Game.lean` already carries the conservation proofs. They do not care where the price comes from, so
they stay.

New, in `Soon/Rumor.lean`, replacing `Soon/Lite.lean`:

- `bleed`: halving with straight lines in between, in whole millionths. Theorem: it never increases.
- `price` and `cost`: the curve and the exact cost of moving along it, rounded in the house's favor.
  Theorems: the price stays within 0 and 100; the area a trade covers does not depend on how it is split (its cost can differ by the rounding, a
  millionth of a USDC per piece, never in the player's favor).
- **No extraction** (`no_extraction`, proven): for any sequence of trades by the players as a whole, never
  net short and ending flat, with no ruling, what they get back is at most what they paid. This is the
  simulation's result as a theorem.
- **Shorts are always covered** (`covered_everywhere`, proven): a short worth at least zero at 100 is worth
  at least zero at every index up to 100, so a ruling can never leave a short owing.
- `mark`: follows the price, moving at most a fixed step per minute. Theorem: that bound.
- Settlement: `real` settles every position at 100, `faded` at the last price; both keep the game's
  conservation invariant (wallets + vaults + burned = minted).

Then, in order: the engine binary and its session test; the server (markets without counters, the ruling, the
opening level from the record); the web app (index chart with the bleed drawn in, "soon" and "nothing
burger" buttons, a liquidation clock on leveraged longs); the on-chain program, which already stores a number
and a status with `confirmed` and `denied`, repointed from heat to the index.

Pull request 52 (heat as a pace) is not merged: this design makes it unnecessary. The limb arithmetic work
(issue 32) is unaffected.

## Seasons end on time (16 Dec 2026)

A season is one week. When the week is up the server closes every market still live with the engine's
`void_market` (positions are paid at the mark, the bonds of an open call go back) and then calls `season_reset`.
Before this, a season waited for its last market to end, and a market with a 7-day half-life takes about five
weeks to fade, so "6 days left" was not true. Consequences:

- The terms of a market no longer carry a date: "real" means proven before the season ends.
- A rumor still open is listed again in the next season at the opening level (the starter list is listed again
  after each reset). A post that was ruled real is never listed again.
- A market closed by the season counts as neither real nor faded in the record that sets the opening level.
- A long on something due far in the future can only win inside a season by selling to later buyers.

No Lean change: both engine operations existed, with their `Conserved` and `Balanced` theorems.

## A floor under the shorts (16 Dec 2026, issues 133 and 152)

**What happened.** In a load test, 363 shorts of 5 units each sold a market from 15 down to 0.5 in a minute,
and the next sync marked it faded. About 18 players shorting with their whole 10,000 could do the same.

**The rule for trades.** A trade is refused when all three hold after it: it sells, the players are net
short, and the price is under `shortFloor` (2.0). The refusal is in `Soon.RumorGame.tradeG`; the test is
`Rumor.underFloor`.

**The rule for liquidations** (issue 152). A liquidation is also a sale along the line, and the first version
of the floor did not stop it: a mob that brought one leveraged long of its own held the market at the floor,
waited five minutes for the mark to follow, and the long's liquidation took the price to 0. Now
(`liquidateFloorG`):

- the liquidated long's whole position still goes to the house at the mark, and the seat is closed;
- the seat is paid the line's price only for the part of the position a sale could move before the floor
  stops it (`Rumor.sellable`);
- the house takes over the rest **for nothing**, and the market counts those units (`floored`) so that the net
  position the price is read from falls by the part sold and no further.

Away from the floor nothing changes: the liquidation is the one it replaces, to the last field
(`liquidateFloorG_plain`).

**Who pays when a long is liquidated at the floor: the long, and nobody else.** It loses what its units under
the floor would have fetched on the line. Every one of those units is priced under 2.0 there, so that is
under 2 play USDC a unit. The house pays nothing for the units it takes over (`liquidateFloorG_equity`). In
the walk-through below the long loses the 2,000 it put in under the old rule and under the new one: the mark
was at 10 and the price at 2 when it was liquidated.

**Why not at the floor price, as issue 152 proposed, and why not the engine's `takeOver`.** `takeOver` moves
the position to the house, and the net position the price is read from is the opposite of the house's
position: taken over that way, the price falls exactly as in a sale. So the units taken over are counted
separately. And they are paid nothing because any payment for units that leave without moving the price can
be collected again and again. One account buys just above the floor, another sells the price back down to it,
the first is liquidated and paid, and the price has not moved, so the round can be repeated. Each round the
house would pay about 2.0 a unit and be left facing one more short opened at about 2.0, which it pays again as
the index bleeds to 0.5. Paid nothing, a round costs the two accounts their fees and gains them nothing.

**The long that cannot sell stays refused.** While the players are net short at the floor a long's sale is
refused until somebody buys. Letting it out through the same take-over at the floor price, or at the line's
price, is the loop above without the wait for a liquidation: one long and one short could run it as fast as
they can click. Letting it out for nothing is safe and useless to the long. So the refusal stays. What a
stuck long can do: sell as soon as anybody buys, sell whatever part leaves the price at or above 2.0, or wait;
if it is liquidated there, it is paid for the part the floor lets through and nothing for the rest.

**What is proven** (`Soon/RumorProofs.lean`, `Soon/RumorGameProofs.lean`):

- `selling_cannot_fade`: take a live market at one moment whose price at net zero is above 0.5 and whose
  price is above 0.5. After any sequence of accepted trades and liquidations at that moment, by any players,
  with syncs anywhere in between, the market is still live and a sync does not mark it faded. When the net
  position is zero or above, the first condition is enough (`selling_cannot_fade_of_net_nonneg`).
- `close_not_underFloor`, `floor_never_stops_a_close`: a sale that leaves the net position at or above zero
  is never refused by the floor. `buy_not_underFloor`: neither is a purchase.
- `sellable_ok`: whatever part of a position a liquidation sells, that sale is not under the floor.
- `liquidateFloorG_equity`: the seat is paid exactly the line's price for the part sold; the house's account
  gains the mark value of the whole position less that payment. `liquidateFloorG_net`: the net position falls
  by the part sold. `liquidateFloorG_conserved`, `liquidateFloorG_inv`: the ledger and the market's books.
- Every earlier theorem holds with the statement it had (`no_extraction`, `covered_everywhere`,
  `tradeG_charges`, `Conserved` for every operation, the court's `Balanced`, and the theorems about
  `liquidateG`, which now describe a liquidation away from the floor).

**The walk-through, through the binary** (`tests/perp/floor.in`, the last 65 commands): one 3x long of 250
units on 2,000, then 17 accounts short with their whole 10,000 each, to a net position of −1,625 and a price
of 2.0. Five minutes later the mark is at 10 and the long is liquidated. Before: its sale took the net
position to −1,875 and the price to 0, and the next tick faded the market. Now: nothing of it can be sold, the
house takes over 250 units, the net position stays at −1,625, the price stays at 1.997 (the bleed has taken a
little in five minutes), the market is live after that tick and the next two, and one more short of a
millionth of a unit is still refused.

**What the bots show** (`npm run bots`, 400 markets a row, 15% ruled real). The four lazy rows are the same
to the last digit under all three sets of rules. The mob is 20 accounts that each short a new market at its
opening with their whole 10,000. "No floor" is `main`; "trades only" is the floor as first built.

| Opens at | No floor: per account | gone in two hours | Trades only: per account | gone in two hours | Now: per account | gone in two hours | a market lasts |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | +176.1 | 100% | −298.6 | 0% | −298.6 | 0% | 44 hours |
| 15 | +674.1 | 100% | −364.0 | 0% | −364.0 | 0% | 44 hours |
| 30 | +467.4 | 0% | +467.4 | 0% | +467.4 | 0% | 94 hours |

The same mob with one more account of its own that first opens a 3x long of up to 250 units on 2,000, to be
liquidated. "The house pays" is what all 21 accounts took out of a market together; a negative number is what
they lost to it.

| Opens at | Trades only: per short account | the house pays | gone in two hours | Now: per short account | the house pays | gone in two hours |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | +286.0 | 3,782 | 100% | −348.4 | −8,906 | 0% |
| 15 | +862.7 | 15,312 | 100% | −326.7 | −8,477 | 0% |
| 30 | +630.3 | 10,640 | 0% | +630.3 | 10,640 | 0% |

With the floor on trades only, the long reopened everything the floor had closed. Now the market lives on and
the 15% that are ruled real cost the mob more than the rest pays. At an opening of 30 nothing changes under
any rule: 20 accounts run out of collateral at an index of about 10, far above the floor, and a short there
is paid by the bleed as before. In every row the long itself loses almost all of its 2,000.

**What a mob can still do.**

- Sell any market down to 2.0, and hold it there for as long as nobody buys.
- Be paid by the bleed: receive the price now, and buy back lower, or be paid at the mark when the market
  fades or the season closes it. At an opening of 30 that still pays a short about 19% (the lazy short row).
- Bring the fade forward. A market held at the floor fades when the bleed has taken 2.0 to 0.5: about two
  half-lives (44 hours in the runs above), where a market opened at 15 and left alone takes about five.
- Lock the longs in, as above, and have a leveraged long among them liquidated for less than a sale away from
  the floor would have fetched.

**Not proven.**

- Anything over time. The theorem is about one moment; the bleed takes every market under 0.5 in the end, as
  designed, and sooner when shorts hold it at the floor.
- That the part a liquidation sells is the most the floor allows. `sellable` checks its own answer against
  the floor, so it can never sell too much (`sellable_ok`); that it never sells too little is shown by
  evaluated examples in `Soon/Rumor.lean`, exact to the millionth of a unit, not by a theorem.
- That the forfeited units are worth under 2.0 each on the line. It follows from the price falling with
  selling, and is not stated as a theorem.
- What the units the house has taken over do to the rest of a market's life. The price goes on being read as
  if players held them, so with everyone flat the price sits above the bled opening level by the slope times
  those units, and players can sell that many units before they count as net short. Each of those units was
  bought on the line by a long who was paid nothing for it, and the house holds it; no theorem says what that
  is worth to anybody. `no_extraction` is about the line and is unchanged, but "never net short" in it now
  means the net position the price is read from, not what the players actually hold.
- What the house pays the shorts when a market fades or is closed by the season, and nothing about the server.

## The tick's order, in the engine (17 Dec 2026, issue 177)

A fuzzer through the binary found two orders of events the rules got wrong. A tick decided whether a market
had faded before it liquidated there, so a liquidation that took the price to 0.5 or under left the market
live, refusing every trade, until the next tick. And a ruling did not liquidate at all, so a long already
under its maintenance margin was paid in full at 100 if the ruling came before the next tick: 400 put in,
24,477 paid out, in `tests/perp/ruling-liquidates-first`.

Now (`Soon/Tick.lean`): a market is brought to the moment, its longs under maintenance margin are liquidated,
and the price is looked at again before anything else is decided. A tick settles the market if it has faded.
A ruling is made on the market as that leaves it; if it has faded, the ruling is refused. Both are theorems
(`tick_live_above_half`, `prepG_margined`, `ruleAt_margined`).

What this changes for a player: a long under its margin at the moment of a ruling loses its position before
the payout, where before it could be paid. A long that still passes the margin test is paid at 100 as before.
Nothing else changes. The real saved game of season 1 replays to the same state under the new order.
