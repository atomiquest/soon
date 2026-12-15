# soon-engine protocol

`lake exe soon-engine` (or `.lake/build/bin/soon-engine`) reads one JSON object per line on standard input
and writes one JSON object per line on standard output, in order. It holds the whole game in memory.

- **No clock.** Commands that depend on time carry `now`, in seconds. Use one clock for all of them and never
  go backwards.
- **No storage.** To restore a game, start a new process and replay every command that was answered
  `"ok":true`, in order. The same commands always give the same state.
- **Refusals change nothing.** `{"ok":false,"error":"..."}` means the state is exactly as before.
- **Units.** Money is play USDC in millionths (`10000000000` is 10,000). Heat and prices are in millionths of
  a point (`500000000` is 500.0). Position `size` is in millionths of a unit (`2000000` is 2 units; negative is
  short). One unit of a market at heat 500.0 is worth 500 play USDC.
- **Numbers can exceed 2^53.** The house LP holds 10^12. Parse replies with a big-integer-safe JSON parser.
- Players and markets are numbered from 0 in the order they were added. A season reset clears the markets, so
  market numbers start again at 0.

Every reply to a state-changing command carries `conserved`: wallets + vaults + burned = minted, computed from
the state. It must always be `true`; treat `false` as a fatal bug.

## Commands

| `cmd` | Fields | Reply on success |
|---|---|---|
| `add_player` | | `player` |
| `open_market` | `now`, `spotter`, `replies`, `reposts`, `quotes`, and `age` (seconds since the post was published; default 0) | `market`, `heat`. Pays the spotter 250 into their wallet. |
| `record` | `market`, `now`, `replies`, `reposts`, `quotes` | `heat`. Refused after the close, or if `now` is before the last reading. |
| `fund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. Moves money from the wallet into the market. |
| `defund` | `now`, `player`, `market`, `amount` | `wallet`, `seat`. Free capital only; the seat must stay above initial margin. |
| `cash_out` | `now`, `player`, `market` | `wallet`, `seat`. Only with no open position: pays any loss from the seat, adds any profit, and moves the whole balance to the wallet. |
| `trade` | `now`, `player`, `market`, `size` | `price` (the house quote: heat moved by the players' net position, ± 0.5% of heat), `seat`. Refused if the market is closed or margin is short. |
| `liquidate` | `market`, `now` | `liquidated`: the players whose seats were under maintenance margin. Call after every `record`. |
| `close_market` | `market`, `now` | `final_heat`, `wallets`. Only at or after `closes_at`. Closes every position at the last heat and pays every player. |
| `void_market` | `market`, `now` | `settled_at`, `wallets`. Admin removal, at any time: closes every position at the current heat and pays every player what their seat is worth. Refused if already settled. |
| `season_reset` | | `wallets`. Only when every market is closed. Everyone back to 10,000; markets cleared. |
| `state` | `now` | `wallets`, `minted`, `burned`, `conserved`, `markets`, `leaderboard`. Changes nothing. |

A `seat` is `{capital, pnl, pos, entry, equity}`. A market in `state` has `market`, `opened_at`, `closes_at`,
`open`, `settled`, `heat`, `readings`, `margin_bps` (5000 in the first hour, then 2000), `vault`, `loss_accum`,
`drift`, `house` (the LP's seat) and `seats` (each with `player`). `drift` is how far the market's engine is
from its balance sheet at the current heat; it is 0 after any operation and can show rounding dust between
them. `leaderboard` is every player with `worth` (wallet plus the value of every seat, never below zero per
seat), highest first.

What the binary does not do, and the server must: sign-in, who may submit and how often, the judge, one market
per post, the 20-market cap, the 2-hour age limit, admin removal, storing the command log, calling `liquidate`
and `close_market` on time.
