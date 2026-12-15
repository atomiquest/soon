# soon-perp protocol

`lake exe soon-perp` (or `.lake/build/bin/soon-perp`) is the SOON index game (`docs/soon-perp.md`) as a
process: one JSON object per line in, one per line out, in order. It holds the whole game in memory.

- **No clock.** Commands that depend on time carry `now`, in seconds. Use one clock and never go backwards.
- **No storage.** To restore a game, start a new process and replay every command answered `"ok":true`.
- **Refusals change nothing.** `{"ok":false,"error":"..."}` means the state is exactly as before.
- **Units.** Everything has six decimals. Money is play USDC in millionths. The index, the mark and prices are
  millionths of a point (`15000000` is 15.0; 100.0 is the top). `size` is millionths of a unit, negative to
  sell. One unit at an index of one point is worth one USDC.
- **Numbers can exceed 2^53.** Parse replies with a big-integer-safe JSON parser.
- Players and markets are numbered from 0. A season reset clears the markets.
- Before acting on a market, a command brings it up to `now`: the mark moves toward the price (at most one
  point a minute), and the market fades if the price is at or below 0.5.

Every reply to a state-changing command carries `conserved` (wallets + vaults + burned = minted, computed).
It must always be `true`.

| `cmd` | Fields | Reply on success |
|---|---|---|
| `add_player` | | `player` |
| `open_market` | `now`, `spotter`, `opening` (0 < opening ≤ 99.0), optional `slope` (default 8000: 0.008 of a point per unit of net long), optional `half` (half-life in seconds, default 86400) | `market`, `price`. Pays the spotter 250. |
| `quote` | `market`, `now`, `size`; optional `player` and `amount` | `cost`, `fee`, `paid`, `price_before`, `price_after`, `allowed`, `mark`. With `player`: `accepted`, whether the game would take this trade from that player after they put in `amount` (default 0). Changes nothing. |
| `fund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. Live markets only. |
| `defund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. The seat must still meet the margin rule. |
| `trade` | `now`, `player`, `market`, `size` | `paid` (negative: received), `price` (after the trade), `mark`, `seat`. |
| `cash_out` | `now`, `player`, `market` | `wallet`, `seat`. Only with no open position. |
| `tick` | `now` | `markets`: for each unsettled market, `mark`, `liquidated` (players) and `faded`; `wallets`. Call it on a timer. |
| `rule_real` | `market`, `now` | `settled_at` (100.0), `wallets`. Live markets only. Settles every position at 100. |
| `void_market` | `market`, `now` | `settled_at` (the mark), `wallets`. Admin removal. |
| `season_reset` | | `wallets`. Only when every market is settled. |
| `state` | `now` | `wallets`, `minted`, `burned`, `conserved`, `markets`, `leaderboard`. Changes nothing. |

**The margin rule.** A long must have equity of at least 33.34% of its notional when it is opened or when
money is taken out, measured at the lower of the mark and the price. It is liquidated by `tick` when its
equity at the mark is under 16.67% of its notional; what is left stays in the seat. A short, or a seat with
no position, must be worth at least zero at 100 (`equity_at_100`), so a short is never liquidated. A trade
that only reduces a position is always accepted.

**A trade's accounting.** The seat is settled to the mark, its position changes by `size`, and its `pnl`
changes by (mark × size) − `paid`. The house takes the other side of both.

A `seat` is `{capital, pnl, pos, entry, equity, equity_at_100}`. A market in `state` has `market`,
`opened_at`, `status` (`live`, `real`, `faded`), `settled`, `price`, `mark`, `opening`, `slope`, `half`,
`bleed` (millionths left), `net` (the players' net position), `vault`, `loss_accum`, `drift`, `house` and
`seats`. `drift` is how far the market's engine is from its balance sheet at the mark; each account's value
is rounded by itself, so a few millionths per account are normal.

What the binary does not do, and the server must: sign-in, who may list a post, the opening level, what
counts as real, storing the command log, calling `tick` on time.
