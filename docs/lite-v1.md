# S👀N lite: the first version to build

Status: draft v0.1, for review. This is the plan for the first playable version. `docs/heat-index.md` is the
full design for later; where the two differ, this document wins for v1.

## The game

A short list of well-known vague posters. When one of them posts something cryptic, a player submits the link
and a market opens on how loud that post gets. Everyone trades it with play money for 48 hours. There is a
leaderboard. That is all.

**Play money only.** No deposits, no tokens, no withdrawals, nothing on chain. Every hard problem in the full
design (insiders, bots, oracle trust, regulation) comes back the moment real money goes in, so v1 keeps it out.

## Rules

**The list.** 5 to 10 accounts, chosen by hand: project accounts and public figures who post about their own
projects. No private individuals.

Proposed by the owner on 2026-12-14. Handles are as given and have not been checked against X; the X reader
(issue L5) must pin each account by its numeric ID, not its handle.

| Handle | Who | Status |
|---|---|---|
| `@sama` | Sam Altman, OpenAI | on the list |
| `@elonmusk` | Elon Musk | on the list; political posts fall under the off-limits topics and get removed |
| `@saylor` | Michael Saylor, Strategy | on the list |
| `@cz_binance` | Changpeng Zhao, Binance founder | on the list |
| `@eastdakota` | Matthew Prince, Cloudflare | on the list |
| `@DarioAmodei` | Dario Amodei, Anthropic | on the list; posts rarely |
| `@finkd` | Mark Zuckerberg, Meta | on the list; posts on X very rarely, so few markets |
| `@mert` | Meant to be Mert Mumtaz, Helius | **confirm the handle**: sources found give his handle as `0xMert` |
| `@therealchaseeb` | Not identified | **confirm who this is** |
| `@clavicular` | Meant to be the streamer Clavicular | **not added**: his handle in sources is `@Clavicular0`, he does not post about a project, and he is in criminal proceedings, an off-limits topic |

**Opening a market.** Any player can submit a link to a post from a listed account that is under 2 hours old.
One market per post, at most 20 markets live at once. The first to submit gets a spotter bonus of 250 play
USDC. Nobody judges whether a post is vague enough: a boring post just makes a flat market. An admin can
remove a market (wrong account, or a post that falls under the off-limits topics in `heat-index.md` section 1).

**Heat.** Every 30 minutes the server reads the post's public counters through the official X API: replies,
reposts, quotes. Counters only ever go up, so heat is built from how much they grew recently:

    S    = 3 × (new quotes) + (new replies) + (new reposts)     over the last 6 hours
    heat = 100 × log2(1 + S), rounded down to one decimal, never below 1.0

For the first 6 hours "new" means everything since the market opened. When people stop engaging, S shrinks and
heat falls, so shorting is a real bet. There is no account weighting and no bot filtering: with play money
nobody is paid to fake it. If someone does it for leaderboard points, an admin removes the market.

**Trading.** Every player starts a season with 10,000 play USDC. Long or short any live market, up to 5x
leverage, 2x in a market's first hour. The counterparty is always the house: one LP account with a large play
balance, quoting the current heat plus or minus a 0.5% spread. Positions below maintenance margin are
liquidated at the current heat.

**Ending.** A market closes 48 hours after it opens. Open positions are closed at the last heat. No confirm,
no deny, no disputes in v1.

**Seasons.** A season is two weeks. The leaderboard ranks players by account value at the end, then everyone
resets to 10,000.

## How it is built

The rules above are small enough that the proven Lean code can be the code that actually runs.

| Part | What | Language |
|---|---|---|
| Engine | `Soon/Engine.lean` as it is today: deposit, trade, liquidate, settle. Unbounded numbers are fine off chain. | Lean |
| Lite rules | Heat from counter snapshots, market lifetime, spotter bonus, season reset, the house LP's quote. With proofs. | Lean |
| Engine binary | A Lean executable that holds the game state and applies one command at a time (JSON in, JSON out). | Lean |
| Server | Accounts and sessions, calls the engine binary, polls the X API on a timer, stores state and history. | TypeScript |
| Web app | The trading screen from the design canvas, the feed, submit-a-post, leaderboard. | TypeScript |

The server never computes a price, a balance or a liquidation itself. It passes commands to the Lean binary
and shows what comes back. That keeps the claim honest: the accounting that runs is the accounting that was
proven.

What the proofs will and will not cover in v1: the balance sheet, withdraw limits and liquidation are proven
(they already are). The server, the X reader and the web app are ordinary tested code. The heat number is
only as right as the counters X returns.

## What it needs that only you can provide

1. **An X developer account and API credits.** Scraping and browser automation are banned by X's developer
   rules, so the official API is the only source. At the rates quoted in `heat-index.md` section 9, one market
   costs about 96 reads, roughly $0.50; 20 live markets is at most about $5 a day. Confirm rates on X's pricing
   page. Describe the use to X honestly when applying: a play-money game that reads public counters of
   posts players submit.
2. **The list of accounts.**
3. **Somewhere to host it** and a name for the site.
4. **How players sign in.** **Decide:** sign in with X (simple, fits the theme) or email.

## What v1 deliberately leaves out

Real money, the Solana program, tokens, discovery of posts across X, grouping posts into rumors, account
quality weighting, confirm and deny, settlement disputes, multiple oracles. All of these are in
`heat-index.md` and the roadmap issues #2 to #7, and none of them block a playable game.

## Order of work

1. Lite rules in Lean, with proofs (`Soon/Lite.lean`).
2. The engine binary.
3. Server with fake heat (a script that replays made-up counters), so the game is playable before any X access.
4. Web app.
5. X reader, once the developer account exists.

Step 3 is where to find out whether this is fun. If it is not, nothing was spent on X.
