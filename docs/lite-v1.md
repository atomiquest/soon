# S👀N lite: the first version to build

Status: draft v0.1, for review. This is the plan for the first playable version. `docs/heat-index.md` is the
full design for later; where the two differ, this document wins for v1.

## The game

When a big account on X posts a rumor or something cryptic, a player submits the link and a market opens on
how loud that post gets. Everyone trades it with play money for 12 hours. There is a
leaderboard. That is all.

**Play money only.** No deposits, no tokens, no withdrawals, nothing on chain. Every hard problem in the full
design (insiders, bots, oracle trust, regulation) comes back the moment real money goes in, so v1 keeps it out.

## Rules

**Whose posts.** Any account with at least 100,000 followers at the moment of submission. Owner decision on
2026-12-14. The threshold keeps private individuals out. Accounts are pinned by numeric ID, not handle. An
admin keeps a blocklist: accounts of anyone under 18, and any account whose markets keep landing on off-limits
topics.

**Featured accounts.** Ten accounts the app highlights and suggests watching. They get no special treatment:
their posts pass the same checks as anyone's. Set by the owner on 2026-12-14, who confirmed every handle; some
are there for fun.

| Handle | Who | Note |
|---|---|---|
| `@sama` | Sam Altman, OpenAI | |
| `@elonmusk` | Elon Musk | political posts are off limits and get removed |
| `@saylor` | Michael Saylor, Strategy | |
| `@cz_binance` | Changpeng Zhao, Binance founder | |
| `@eastdakota` | Matthew Prince, Cloudflare | |
| `@DarioAmodei` | Dario Amodei, Anthropic | posts rarely |
| `@finkd` | Mark Zuckerberg, Meta | posts on X very rarely |
| `@mert` | Mert Mumtaz, Helius | |
| `@therealchaseeb` | Not identified by search; confirmed by the owner | |
| `@clavicular` | The streamer Clavicular | posts about his criminal proceedings are off limits and get removed |

**Only rumors and vague posts.** Owner decision on 2026-12-14: this is the whole theme, so it is checked at the
door. A post qualifies when it hints at news without giving it. Any one of these is enough:

- it teases something unannounced without saying what ("big things coming", "soon", 👀);
- it claims inside knowledge without the content ("hearing things", "sources say", "can't say much yet");
- it passes on a rumor about a project, product or company, at second hand.

It does not qualify when it is a plain announcement with the facts in it, an opinion, a price call, a joke with
no hint in it, or a reply to another post. Parody of vague posting counts as vague.

**The judge.** Each submission goes to a language model with the post's text and these rules. It returns
three things: qualifies or not, a vagueness score from 0 to 100, and whether the post touches an off-limits
topic (`heat-index.md` section 1: people's private lives, death, violence, health, elections, criminal
accusations). A market opens only if it qualifies, scores at least 60, and is clear of off-limits topics. The
score is shown on the market. A refusal tells the player why. The judge will be inconsistent at the margins:
an admin can overturn it either way, and the verdict is stored with the market. The judge decides only whether
a market opens. It never touches heat, prices or balances.

**Opening a market.** Any player can submit a link to a top-level post under 2 hours old that passes the
checks above. One market per post, at most 20 markets live at once, at most 3 submissions per player per hour.
The first to submit a post that opens gets a spotter bonus of 250 play USDC. An admin can remove a market, and
players can report one.

**Heat.** Every 30 minutes the server reads the post's public counters through the official X API: replies,
reposts, quotes. Counters only ever go up, so heat is built from how fast they are growing: the post's pace.

    S    = 3 × (new quotes) + (new replies) + (new reposts)     per hour
    heat = 100 × log2(1 + S), rounded down to one decimal, never below 1.0

Once a post is an hour old, "new" is what the counters gained over the last hour. The counters an hour ago
are read off the straight line between the two readings around that moment. A post younger than an hour has
everything it has so far scaled up to an hour (with its age counted as at least ten minutes). When people stop
engaging, S shrinks and heat falls within the hour, so shorting is a real bet.

Changed on 2026-12-15 (issue #39) from growth over the last 6 hours: with that, heat climbed for
hours while the window filled, whatever the post, and "buy at the open" was free money. There is no account weighting and no bot filtering: with play money
nobody is paid to fake it. If someone does it for leaderboard points, an admin removes the market.

**Opening heat.** A market does not start at the floor. Its first heat is the buzz the post already has when
it is submitted (the post started at zero, some minutes ago). Decided 2026-12-14 after testing: a market that
opened at 1.0 and jumped at its first reading let the first trader turn 10,000 into millions.

**Trading.** Every player starts a season with 10,000 play USDC. Long or short any live market, up to 5x
leverage, 2x in a market's first hour. The counterparty is always the house: one LP account with a large play
balance, quoting the current heat, moved by how one-sided the players are (50,000 of net notional moves the price by
100%), plus or minus a 0.5% spread. The house has no margin to keep: it is the mint. Positions below maintenance margin are
liquidated at the current heat.

**Ending.** A market closes 12 hours after it opens. (The first plan said 48. By then nearly every post has
gone quiet, every market ended at the 1.0 floor and shorting was free money; decided 2026-12-14 after testing.) Open positions are closed at the last heat. No confirm,
no deny, no disputes in v1.

**Seasons.** A season is one week. The leaderboard ranks players by account value at the end, then everyone
resets to 10,000.

## How it is built

The rules above are small enough that the proven Lean code can be the code that actually runs.

| Part | What | Language |
|---|---|---|
| Engine | `Soon/Engine.lean` as it is today: deposit, trade, liquidate, settle. Unbounded numbers are fine off chain. | Lean |
| Lite rules | Heat from counter snapshots, market lifetime, spotter bonus, season reset, the house LP's quote. With proofs. | Lean |
| Engine binary | A Lean executable that holds the game state and applies one command at a time (JSON in, JSON out). | Lean |
| Server | Accounts and sessions, calls the engine binary, polls the X API on a timer, stores state and history. | TypeScript |
| Judge | Sends a submitted post's text and the rules to a language model; stores the verdict. Opens or refuses a market, nothing else. | TypeScript |
| Web app | The trading screen from the design canvas, the feed, submit-a-post, leaderboard. | TypeScript |

The server never computes a price, a balance or a liquidation itself. It passes commands to the Lean binary
and shows what comes back. That keeps the claim honest: the accounting that runs is the accounting that was
proven.

What the proofs will and will not cover in v1: the balance sheet, withdraw limits and liquidation are proven
(they already are). The server, the X reader and the web app are ordinary tested code. The heat number is
only as right as the counters X returns.

## What it needs that only you can provide

0. **A language model API key** for the judge (one short call per submission).
   Check X's developer terms first: they restrict what API content may be used for with AI models. Classifying
   one post is not training a model, but confirm it is allowed before building on it.
1. **An X developer account and API credits.** Scraping and browser automation are banned by X's developer
   rules, so the official API is the only source. At the rates quoted in `heat-index.md` section 9, one market
   costs about 96 reads, roughly $0.50; 20 live markets is at most about $5 a day. Confirm rates on X's pricing
   page. Describe the use to X honestly when applying: a play-money game that reads public counters of
   posts players submit.
2. **The list of accounts.**
3. **Somewhere to host it** and a name for the site.
4. **How players sign in.** **Decide:** sign in with X (simple, fits the theme) or email.

## What v1 deliberately leaves out

Real money, the Solana program, tokens, automatic discovery of posts (players find them), grouping posts into rumors, account
quality weighting, confirm and deny, settlement disputes, multiple oracles. All of these are in
`heat-index.md` and the roadmap issues #2 to #7, and none of them block a playable game.

## Order of work

1. Lite rules in Lean, with proofs (`Soon/Lite.lean`).
2. The engine binary.
3. Server with fake heat (a script that replays made-up counters), so the game is playable before any X access.
4. Web app.
5. X reader, once the developer account exists.

Step 3 is where to find out whether this is fun. If it is not, nothing was spent on X.
