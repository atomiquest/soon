> **Historical.** This describes the heat game, which was removed on 15 Dec 2026 and replaced by the SOON index
> perp (`soon-perp.md`). Nothing here is built or running any more.

# The heat index

Status: draft v0.1, for review. This is a specification, not code. Nothing here is built.

The heat index is the price of a S👀N market: one number per rumor, saying how loud X is about it right now.
This document says what a rumor is, how its heat is computed, how a market starts and ends, and who is trusted
for what. Where a choice is a proposal that needs a decision, it is marked **Decide**.

## 1. What can be a market

A **rumor** is three things fixed at listing:

- a **subject**: a project, product or company with an official X account, recorded at listing and never changed;
- a **claim type** from a fixed list: token launch, exchange listing, fundraise, partnership, product release,
  acquisition, shutdown;
- a **source post**: the vague post that started it.

Not listable, ever:

- Rumors about a person: someone being fired, arrested, ill, dating, dead. A named founder "launching a token"
  is a claim about the project and is fine; "X is leaving the company" is not.
- Rumors about private individuals in any form.
- Death, violence, health, elections, criminal accusations.
- Anything where trading the market could plausibly cause the event.

A source post is eligible when its author has account quality ≥ 0.5 (section 3) and at least 5,000 followers,
the post names no explicit claim (that is what makes it vague), and the subject can still be identified.

## 2. Inputs

Heat is computed from **events**. An event is one post by one account that belongs to the rumor:

| Kind | What it is | Weight `w` |
|---|---|---|
| Linked post | A post by a different account, grouped into the rumor (section 4) | 5 |
| Quote | A quote post of any post in the rumor | 3 |
| Reply | A reply to any post in the rumor | 1 |
| Repost | A repost of any post in the rumor | 1 |

Likes are not counted: they are the cheapest signal to fake and they cost a separate read.

**One account, one count.** Per rumor, per kind, an account counts once per 24 hours. Fifty replies from one
account are one reply.

## 3. Account quality

Every account has a quality `q` between 0 and 1, computed from public profile data only:

    q = 0                                     if account age < 90 days, or followers < 50
    q = min(1, log10(followers) / 5) × min(1, age_days / 730)      otherwise

So a two-year-old account with 100,000 followers has `q = 1`; a one-year-old account with 1,000 followers has
`q = 0.6 × 0.5 = 0.3`; anything created in the last three months counts for nothing.

**Concentration cap.** After weighting, no single account may contribute more than 5% of a rumor's score `S`
(section 5). Anything above is dropped.

This is deliberately simple. It makes fake heat cost aged accounts with real followers, which is expensive but
not impossible. See section 10.

## 4. Which posts belong to a rumor

Replies, quotes and reposts belong by construction: they point at a post already in the rumor.

A **linked post** is a post by another account about the same subject and claim type, published within 14 days
of the source post. Deciding that needs a language model, and a model is not deterministic. So the rule is:

- The oracle decides membership and **publishes the list of post IDs** in the rumor, every epoch.
- Given that list and the engagement data, the index is fully determined by this document. Anyone can recompute
  it and must get the same number.
- A wrong membership decision is handled by a dispute (section 8), not by rerunning a model.

A post is only added when two separate model runs both assign it to the rumor with confidence ≥ 0.8. Posts by
the subject's official account are never linked posts: they are settlement evidence (section 7).

## 5. The formula

Time is cut into **epochs** of 5 minutes. At the end of each epoch, at time `t`:

    S(t) = Σ over events e in the last 24 hours of
           w(kind of e) × q(author of e) × 0.5 ^ ((t − time of e) / 6 hours)

    raw(t)  = 100 × log2(1 + S(t))
    heat(t) = raw(t), but moved at most 10% from heat(t − 1 epoch), and never below 1.0

- The 6-hour half-life makes heat fall by itself when people stop talking.
- The logarithm means each doubling of attention adds 100 points. Going from 400 to 500 takes as much new
  attention as everything that came before.
- The 10% cap per epoch is a circuit breaker. A real spike still gets there, over several epochs; an oracle
  mistake or a burst of fake accounts cannot move the price all at once. Traders get time to react.

On chain, heat is a `u64` in millionths of a point (412.8 is stored as `412800000`), the same 1e6 scale the
engine uses for prices.

**Worked example.** In the last few minutes a rumor got: 2 linked posts from accounts with `q = 1`, 10 quotes
averaging `q = 0.5`, 40 replies averaging `q = 0.25`. Ignoring decay: `S = 2×5×1 + 10×3×0.5 + 40×1×0.25 = 35`,
so `raw = 100 × log2(36) ≈ 517`. Six hours later with nothing new, `S = 17.5` and `raw ≈ 421`.

**Decide:** the weights (5/3/1/1), the half-life (6 h), the cap (10%) and the quality formula are first guesses.
They should be tuned on recorded data from the paper-trading version before anything else depends on them.

## 6. Listing

1. The oracle detects an eligible source post, or a user submits one.
2. It publishes a **listing notice**: source post ID, subject, official account, claim type.
3. The market opens for trading **30 minutes after the notice**, not when the post is found. Everyone sees the
   notice at the same time. Heat starts from the formula, not from zero.
4. For the first hour after opening, leverage is capped at 2x (already in `Soon/Heat.lean`), and open interest
   per account is capped. **Decide:** the per-account cap.
5. The author of the source post may register a wallet to receive a share of the market's fees.

The point of steps 3 to 5 is the poster. Whoever writes "big things coming 👀" knows it before anyone else and
can open a position first. The delay removes the head start on the post itself, the caps limit how much an
early position can make, the fee share pays them for posting instead of trading, and profit warmup (issue #5)
stops quick in-and-out. **None of this prevents a poster from trading through a wallet nobody can link to
them.** It makes it less profitable. That limit is permanent and should be said to users.

## 7. How a market ends

| Outcome | Trigger | Effect |
|---|---|---|
| Confirmed | The subject's official account, or its official website, states that the claimed event will happen or has happened | heat × 2, market settles |
| Denied | The official account explicitly denies it | heat ÷ 5, market settles |
| Delisted | Heat stays below 50 for 12 hours in a row, or the market is 30 days old | settles at the last heat |

Rules for the gray areas:

- A second vague post from the official account ("soon") confirms nothing. The market stays live.
- A confirmation of a different claim type (a partnership, when the rumor was a token launch) is not a
  confirmation.
- A deleted source post is not a denial. Engagement on deleted posts stops counting from the deletion.
- Press reports, leaks and "sources say" confirm nothing. Only the official account or site does.

**Halt before settling.** Between an official post and the oracle acting on it, anyone who has seen the post
can trade against a price that is about to double or drop by 80%. So when the oracle sees a candidate
confirmation or denial it first **halts** the market (no new positions; closing is allowed), then proposes the
settlement, then settles after the challenge window (section 8). This needs a `halted` status on chain, which
does not exist yet.

The subject itself always knows before the oracle. A project can open a long and then confirm. The halt does
not fix that; position caps and warmup limit it. Same permanent limit as the poster's.

## 8. The oracle, and who is trusted

**Today: one key, run by the team.** Whoever holds it sets every price and decides every settlement. The proofs
in this repository say the engine accounts correctly for any price it is given. They say nothing about whether
the price is honest. For paper trading and devnet that is acceptable. For real money it is not.

What makes the oracle checkable, in the order to build it:

1. **Publish the inputs.** Every epoch: the rumor's post IDs, the per-event `(kind, author, time)` list, the
   `q` used for each author, `S`, and the heat. Anyone can recompute. (X's rules limit redistributing post
   content; IDs are the intended way to share. Check the current limits before building.)
2. **Rules the chain enforces itself.** The program can refuse a heat post that moves more than 10% from the
   last one, refuse posts closer together than one epoch, and refuse trades when the last post is too old.
   These are small, and provable in Lean like `post_ok`. They bound the damage a stolen or wrong key can do
   per epoch.
3. **Disputable settlements.** A confirmation or denial is *proposed*, with the URL of the official statement.
   For 2 hours anyone can challenge by posting a bond. Unchallenged, it settles. Challenged, it goes to a
   resolver. **Decide:** the resolver. A team multisig first; an external optimistic oracle later.
4. **Several oracle operators** who must agree, instead of one key.

Heat posts are not individually disputable: there is one every 5 minutes. Rules 1 and 2 are the protection
there.

## 9. Getting the data

- **Scraping is out.** X's developer rules prohibit scraping and browser automation and say violations end in a
  permanent ban. The only route is the official API.
- **The use case needs X's approval.** Developers must disclose what they build, and X's restricted-use rules
  prohibit, among other things, tracking users or their content. A product that watches specific accounts and
  prices their posts is close enough to that line that it must be put to X before building on it. If X says
  no, there is no product on X data. **This is the largest non-technical risk in the project.**
- **Cost.** Third-party summaries of X's 2026 pricing put pay-per-use at $0.005 per post read and $0.010 per
  user read, with a cap of 3 million post reads a month. Confirm on X's own pricing page before budgeting. At
  those rates, a market with 2,000 new events a day costs about $10 a day in post reads, plus up to $20 the
  first time each author is seen (cache `q` for 30 days). The cap is about 100,000 post reads a day in total:
  roughly 50 markets that busy. More than that means an enterprise contract.
- So the number of live markets is a budget decision. **Decide:** how many markets v1 runs.

## 10. Known ways to attack it

| Attack | What limits it | What does not |
|---|---|---|
| Bot swarm fakes heat | Account age and follower floor, one count per account, 5% concentration cap, 10% per-epoch cap | Bought aged accounts with real followers |
| Poster trades their own rumor | 30-minute listing delay, 2x and position caps in the first hour, warmup, fee share | A wallet that cannot be linked to them |
| Project trades, then confirms | Halt on candidate confirmation, position caps, warmup | They always know first |
| Someone shorts, then gets it "denied" | Only the official account can deny | The project doing exactly that |
| Oracle key stolen or operator dishonest | On-chain move cap and staleness check, published inputs, settlement disputes | A patient attacker moving 10% per epoch until noticed |
| Coordinated real accounts pump heat | Logarithm: each extra 100 points needs double the attention | Nothing. That is the market working, and it is also manipulation. |
| Wrong posts grouped into a rumor | Two model runs, published membership list, disputes | Slow drift nobody checks |

## 11. What this needs on chain that does not exist

In `Program.lean` and `Soon/Heat.lean` today a market has heat, a status and an authority. This design adds:

- an epoch counter or timestamp on each heat post, and a staleness check before trades;
- the 10% move cap and minimum spacing between posts, enforced by the program;
- a `halted` status, a `proposed` settlement with a challenge deadline, and the resolver's instruction;
- the subject's official account and claim type recorded at init (issue #1 adds init);
- a per-account open-interest cap for the first hour.

Each should be an issue of its own, with the pure rule proven in `Soon/Heat.lean` first.

## 12. Open decisions

1. Formula constants (section 5): tune on recorded data.
2. Per-account open-interest cap in the first hour (section 6).
3. Settlement resolver (section 8).
4. Number of live markets in v1, which sets the data budget (section 9).
5. Whether to ask X about the use case now or after the paper-trading version exists (section 9).
6. Confirm ×2 and deny ÷5 are from the first sketch. With a logarithmic index, ×2 is a very large move:
   it corresponds to squaring the attention. Should a confirmation add a fixed number of points instead?
