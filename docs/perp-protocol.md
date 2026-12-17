# soon-perp protocol

`lake exe soon-perp` (or `.lake/build/bin/soon-perp`) is the SOON index game (`docs/soon-perp.md`) as a
process: one JSON object per line in, one per line out, in order. It holds the whole game in memory.

- **No clock.** Commands that depend on time carry `now`, in seconds. Use one clock and never go backwards.
- **No storage.** To restore a game, start a new process and replay every command answered `"ok":true`.
- **Refusals change nothing.** `{"ok":false,"error":"..."}` means the state is exactly as before.
- **Units.** Everything has six decimals. Money is play USDC in millionths. The index, the mark and prices are
  millionths of a point (`15000000` is 15.0; 100.0 is the top). `size` is millionths of a unit, negative to
  sell. One unit at an index of one point is worth one USDC.
- **Numbers can exceed 2^53.** Parse replies with a big-integer-safe JSON parser. The server's own door
  (`parseReply` in `server/src/engine.ts`) reads a whole number of 16 digits or more as a string of its digits
  and passes it through unchanged.
- Players and markets are numbered from 0. A season reset clears the markets.
- Before acting on a market, a command brings it up to `now`: the mark moves toward the price (at most one
  point a minute), and the market fades if the price is at or below 0.5.

Every reply to a state-changing command carries `conserved` (wallets + vaults + burned = minted, computed).
It must always be `true`. Replies from the claim commands, `tick` and `state` also carry `balanced`: the court
holds exactly the bonds of the open claims. A bond is destroyed when posted and created again when paid out,
so `conserved` holds at every moment without an escrow account.

| `cmd` | Fields | Reply on success |
|---|---|---|
| `add_player` | | `player` |
| `open_market` | `now`, `spotter`, `opening` (0 < opening ≤ 99.0), optional `slope` (default 8000: 0.008 of a point per unit of net long), optional `half` (half-life in seconds, default 86400) | `market`, `price`. Pays the spotter 250. |
| `quote` | `market`, `now`, `size`; optional `player` and `amount` | `cost`, `fee`, `paid`, `price_before`, `price_after`, `allowed`, `under_floor` (the floor under the shorts would refuse this trade), `mark`. With `player`: `accepted`, whether the game would take this trade from that player after they put in `amount` (default 0). Changes nothing. |
| `fund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. Live markets only. |
| `defund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. The seat must still meet the margin rule. |
| `trade` | `now`, `player`, `market`, `size` | `paid` (negative: received), `price` (after the trade), `mark`, `seat`. |
| `cash_out` | `now`, `player`, `market` | `wallet`, `seat`. Only with no open position. |
| `tick` | `now` | `markets`: for each unsettled market, `mark`, `liquidated` (players), `upheld` (an undisputed claim's window passed: the market was ruled real and the claimant paid the bond back plus the finder's 250) and `faded` (bonds of a claim still open go back); `wallets`. Call it on a timer. |
| `rule_real` | `market`, `now` | `settled_at` (100.0), `liquidated` (players), `wallets`. Live markets only. The market is first brought to `now` as a tick would: longs under maintenance margin are liquidated (`liquidated`), and if that fades the market the ruling is refused. Then every position settles at 100. If a claim is open on the market it stands: the claimant is paid. |
| `claim` | `now`, `player`, `market` | `wallet`, `claim`. The player says the post is real and posts the bond (500). One open claim per live market. |
| `dispute` | `now`, `player`, `market` | `wallet`, `claim`. Another player disputes an undisputed claim inside its window (6 hours) and posts the same bond. |
| `reject_claim` | `market`, `now` | `wallets`. The moderator finds the claim wrong: the disputer is paid both bonds, or with no disputer the bond is gone. The market carries on. |
| `void_market` | `market`, `now` | `settled_at` (the mark), `wallets`. Admin removal. Bonds of a claim still open go back. |
| `season_reset` | | `wallets`. Only when every market is settled. |
| `state` | `now` | `wallets`, `minted`, `burned`, `held` (bonds the court owes back), `conserved`, `balanced`, `bond`, `finder`, `markets`, `claims` (one per market: `null` or `{claimant, made_at, disputer, expires_at}`), `leaderboard`. Changes nothing. |

**The margin rule.** A long must have equity of at least 33.34% of its notional when it is opened or when
money is taken out, measured at the lower of the mark and the price. It is liquidated by `tick` when its
equity at the mark is under 16.67% of its notional; what is left stays in the seat. A short, or a seat with
no position, must be worth at least zero at 100 (`equity_at_100`), so a short is never liquidated. A trade
that only reduces a position is always accepted.

**The floor under the shorts.** A `trade` that sells, leaves the players net short and leaves the price under
2.0 is refused, whoever makes it, with `"error":"Too many shorts already: the index cannot be pushed lower."`
(every other refusal of a trade says `"refused"`). A purchase, and a sale that leaves the players flat or net
long, are never refused by it. A liquidation by `tick` sells along the line only the part of the position
that rule lets through; the house takes over the rest for nothing, and the market's `floored` counts those
units. `net` is the position the price is read from: what the players hold plus `floored`.

**A trade's accounting.** The seat is settled to the mark, its position changes by `size`, and its `pnl`
changes by (mark × size) − `paid`. The house takes the other side of both.

A `seat` is `{capital, pnl, pos, entry, equity, equity_at_100}`. A market in `state` has `market`,
`opened_at`, `status` (`live`, `real`, `faded`), `settled`, `price`, `mark`, `opening`, `slope`, `half`,
`bleed` (millionths left), `net` (the net position the price is read from), `floored` (units taken over at the floor, counted in `net`), `vault`, `loss_accum`, `drift`, `house` and
`seats`. `drift` is how far the market's engine is from its balance sheet at the mark; each account's value
is rounded by itself, so a few millionths per account are normal.

**The order inside a tick** (`Soon/Tick.lean`, proven). For each unsettled market: bring it to `now`; liquidate
every long under maintenance margin; look at the price again at the same moment (the mark does not move a
second time); then an undisputed claim whose window has passed stands, or else the market is settled if it
has faded. So after a tick no live market has its price at 0.5 or under, and a liquidation that takes the
price there fades the market in the same tick.

What the binary does not do, and the server must: sign-in, who may list a post, the opening level, what
counts as real, storing the command log, calling `tick` on time.
