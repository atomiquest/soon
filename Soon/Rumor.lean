import Soon.Engine

/-!
# S👀N as a perp: the SOON index

`docs/soon-perp.md` is the design. This file holds its definitions as pure functions. The theorems about
them are in `Soon/RumorProofs.lean`.

Each market is one vague post and one number from 0 to 100, the **SOON index**: the crowd's odds that what
the post hints at turns out real. There is no outside price.

- **The curve.** The house sells and buys along a straight line: the level is the opening level plus a slope
  times the players' net long position.
- **The bleed.** The whole line is scaled by a factor that halves every half-life. This is the funding of the
  perp: longs pay it through the price, shorts and the house receive it.
- **The price** is bleed × level. **The cost** of a trade is the exact area under the line, times the bleed,
  rounded against the player.
- **The mark** follows the price but moves at most one point a minute. Liquidations use the mark.
- **Status.** A market is live until it is ruled real (everything settles at 100) or fades (the price falls
  to 0.5 or below, and everything settles at the mark).
- **The floor under the shorts.** A sale that leaves the players net short with the price under 2.0 is
  refused, so selling alone cannot take a market to 0.5: only the bleed can.

Index points, position sizes and play USDC all have six decimals, like the engine's prices. Times are in
seconds. One whole unit at an index of one point is worth one USDC.

Not from Percolator: these are the game's own rules. The engine in `Soon/Engine.lean` does the accounting.
-/

namespace Soon.Rumor

/-- Six decimals: one index point, one unit of size, one USDC. -/
def unit : Nat := 1000000

/-- The index when a post is ruled real: 100.0. -/
def top : Nat := 100 * unit

/-- A market whose price is at or below this has faded: 0.5. -/
def fadedAt : Nat := unit / 2

/-- No trade may push the level of the line above this: 99.0. The price can then never reach `top` by trading. -/
def maxLevel : Nat := 99 * unit

/-- No sale may leave the players net short with the price under this: 2.0. It is above `fadedAt`, so a
market cannot be sold down to where it fades (`Soon.RumorGame.selling_cannot_fade`). -/
def shortFloor : Nat := 2 * unit

/-! ## The bleed -/

/-- The fraction of the line that is left `t` seconds after the market opened, in millionths: it halves every
`half` seconds, and between two halvings it runs along the straight line between them. -/
def bleed (half t : Nat) : Nat :=
  let base := unit / 2 ^ (t / half)
  base - base * (t % half) / (2 * half)

/-! ## The curve -/

structure Curve where
  /-- The opening level, in millionths of a point. -/
  opening : Nat
  /-- How many millionths of a point the level rises for each whole unit the players are net long. -/
  slope : Nat
  /-- The half-life of the bleed, in seconds. -/
  half : Nat
deriving Repr, DecidableEq

/-- The level of the line when the players are net long `net`, times `unit` (kept exact: no division). -/
def levelE (c : Curve) (net : Int) : Int := (c.opening : Int) * unit + (c.slope : Int) * net

/-- A net position the line allows: the level is between 0 and `maxLevel`. -/
def allowed (c : Curve) (net : Int) : Prop := 0 ≤ levelE c net ∧ levelE c net ≤ (maxLevel : Int) * unit

instance (c : Curve) (net : Int) : Decidable (allowed c net) := by unfold allowed; exact inferInstance

/-- The price `t` seconds after opening, with the players net long `net`. -/
def price (c : Curve) (t : Nat) (net : Int) : Nat :=
  ((bleed c.half t : Int) * levelE c net).toNat / (unit * unit)

/-- **The floor under the shorts.** A trade of `size` from net position `net` at time `t` is under the floor
when it sells, leaves the players net short, and leaves the price under `shortFloor`. The game refuses such a
trade. A purchase never is, and neither is a sale that leaves the players flat or net long: at net zero the
price is the bled opening level, which no trade moves. -/
def underFloor (c : Curve) (t : Nat) (net size : Int) : Prop :=
  size < 0 ∧ net + size < 0 ∧ price c t (net + size) < shortFloor

instance (c : Curve) (t : Nat) (net size : Int) : Decidable (underFloor c t net size) := by
  unfold underFloor; exact inferInstance

/-- How far a sale of `q` units can go before the floor stops it: the lowest the players' net position may be
taken is zero when the price at net zero is already under `shortFloor`, and otherwise the net position at
which the price is exactly at `shortFloor` (the level `shortFloor / bleed`, found by one division). Between 0
and `q`. Only used when the whole sale is under the floor. -/
def sellTo (c : Curve) (t : Nat) (net q : Int) : Int :=
  let b : Int := bleed c.half t
  let room := if price c t 0 < shortFloor then net
    else net + (b * levelE c 0 - (shortFloor : Int) * unit * unit) / (b * c.slope)
  max 0 (min q room)

/-- **How much of a sale of `q` units the floor lets through.** All of it when the whole sale is not under the
floor. Otherwise the part that can be sold before the floor stops it (`sellTo`), and that part is checked
against `underFloor` itself: if the check failed it would be zero. So whatever this returns, a sale of that
size is not under the floor (`sellable_ok`). A liquidation sells this much along the line. -/
def sellable (c : Curve) (t : Nat) (net q : Int) : Int :=
  if ¬ underFloor c t net (-q) then q
  else if ¬ underFloor c t net (-(sellTo c t net q)) then sellTo c t net q
  else 0

/-- Twice the area under the line from `net` to `net + size`, times `unit`. Exact, and it adds up:
`area2 c n a + area2 c (n + a) b = area2 c n (a + b)`. Negative for a sale. -/
def area2 (c : Curve) (net size : Int) : Int :=
  (2 * (c.opening : Int) * unit + (c.slope : Int) * (2 * net + size)) * size

/-- Division rounded up. -/
def cdiv (x : Int) (d : Nat) : Int := -((-x) / (d : Int))

/-- What moving the players' net position from `net` to `net + size` costs at time `t`, in millionths of a
USDC, before the fee. Positive: the player pays. Negative: the player receives. Rounded up, so always against
the player. -/
def cost (c : Curve) (t : Nat) (net size : Int) : Int :=
  cdiv ((bleed c.half t : Int) * area2 c net size) (2 * unit * unit * unit)

/-- The fee on a trade: 0.5% of what it moves, rounded up. It goes to the house. -/
def fee (x : Int) : Nat := (x.natAbs * 50 + 9999) / 10000

/-- What the player pays in all (negative: receives). -/
def pay (c : Curve) (t : Nat) (net size : Int) : Int := cost c t net size + fee (cost c t net size)

/-! ## The mark -/

/-- The mark may move this far per second: one point a minute. -/
def markRate : Nat := unit / 60

/-- Move `mark` toward `target` by at most `step`. -/
def follow (mark target step : Nat) : Nat :=
  if mark ≤ target then min target (mark + step) else max target (mark - step)

/-! ## A market -/

inductive Status where
  | live
  /-- Ruled real: everything settles at `top`. -/
  | real
  /-- The price fell to `fadedAt` or below: everything settles at the mark. -/
  | faded
deriving Repr, DecidableEq

structure Market where
  curve : Curve
  openedAt : Nat
  /-- The mark, and when it was last moved. -/
  mark : Nat
  markAt : Nat
  status : Status
deriving Repr

/-- A new market: the mark starts at the opening level. -/
def openMarket (c : Curve) (now : Nat) : Market := ⟨c, now, c.opening, now, .live⟩

/-- The price now, with the players net long `net`. -/
def priceAt (m : Market) (now : Nat) (net : Int) : Nat := price m.curve (now - m.openedAt) net

/-- Bring a live market up to `now`: the mark follows the price, and the market fades if the price is at or
below `fadedAt`. A market that is no longer live does not change. -/
def touch (m : Market) (now : Nat) (net : Int) : Market :=
  match m.status with
  | .live =>
    let p := priceAt m now net
    let mark := follow m.mark p (markRate * (now - m.markAt))
    { m with mark := mark, markAt := max m.markAt now, status := if p ≤ fadedAt then .faded else .live }
  | _ => m

/-- The moderator rules the post real. Only a live market can be ruled. -/
def ruleReal (m : Market) : Option Market :=
  match m.status with
  | .live => some { m with mark := top, status := .real }
  | _ => none

/-- The price every position is settled at once a market is no longer live. -/
def settleAt (m : Market) : Option Nat :=
  match m.status with
  | .live => none
  | .real => some top
  | .faded => some m.mark

/-! ## Margin

A long may use leverage: it is liquidated when its equity at the mark no longer covers the maintenance
margin, as in the engine. A short posts the whole jump: its equity must stay at or above zero even at `top`,
so a ruling can never leave it owing. -/

/-- A short (or flat) account is covered if it would still be worth something at 100. -/
def covered (a : Account) : Prop := 0 ≤ equityAt top a

instance (a : Account) : Decidable (covered a) := by unfold covered; exact inferInstance

/-! ## Checks by evaluation: the numbers in `docs/soon-perp.md` -/

/-- One day half-life: nothing lost at the start, a quarter after half a day, half after a day. -/
example : bleed 86400 0 = 1000000 ∧ bleed 86400 43200 = 750000 ∧ bleed 86400 86400 = 500000
    ∧ bleed 86400 172800 = 250000 := by decide +kernel

/-- The example curve: opens at 15, 0.008 of a point per unit, one day half-life. -/
def example15 : Curve := ⟨15 * unit, 8000, 86400⟩

/-- Buying the first unit costs 15.004; the fee on it is 0.07502; selling it straight back returns 15.004
before the fee. A short of one unit from flat receives 14.996 before the fee. -/
example : cost example15 0 0 1000000 = 15004000 ∧ fee 15004000 = 75020
    ∧ cost example15 0 1000000 (-1000000) = -15004000 ∧ cost example15 0 0 (-1000000) = -14996000 := by
  decide +kernel

/-- 720 units of net long take the price from 15 to 20.76; a day later the same position prices at 10.38. -/
example : price example15 0 0 = 15000000 ∧ price example15 0 720000000 = 20760000
    ∧ price example15 86400 720000000 = 10380000 := by decide +kernel

/-- The floor on the example curve at its opening: 1,625 units of net short take the price from 15 to exactly
2.0, and that sale is accepted; one more unit short is refused; so is one short of 1,626 units from flat. A
long that sells into a net long or flat book is never refused, and neither is a purchase. A day later the
bled level is 7.5 and the floor is reached at 1,375 units of net short. -/
example : price example15 0 (-1625000000) = 2000000 ∧ ¬ underFloor example15 0 0 (-1625000000)
    ∧ underFloor example15 0 (-1625000000) (-1000000) ∧ underFloor example15 0 0 (-1626000000)
    ∧ ¬ underFloor example15 0 100000000 (-100000000) ∧ ¬ underFloor example15 0 (-1625000000) 1000000
    ∧ price example15 86400 (-1375000000) = 2000000 ∧ underFloor example15 86400 (-1375000000) (-1000000) := by
  decide +kernel

/-- What the floor lets a liquidation sell, on the example curve. At its opening the floor is at a net
position of −1,625 units. With the players already there, nothing of a 250-unit long can be sold. From −1,000
a 1,000-unit long sells 625 units, and one millionth of a unit more would be under the floor. A long whose
sale leaves the players net long sells all of it. From +100 a 2,000-unit long sells 1,725. Three days later
the price at net zero is 1.875, under the floor: a long sells down to a flat book and no further. -/
example : sellable example15 0 (-1625000000) 250000000 = 0
    ∧ sellable example15 0 (-1000000000) 1000000000 = 625000000
    ∧ underFloor example15 0 (-1000000000) (-625000001)
    ∧ sellable example15 0 250000000 250000000 = 250000000
    ∧ sellable example15 0 100000000 2000000000 = 1725000000
    ∧ price example15 259200 0 = 1875000
    ∧ sellable example15 259200 100000000 300000000 = 100000000
    ∧ sellable example15 259200 (-5) 300 = 0 := by
  decide +kernel

/-- The mark moves at most one point a minute toward the price, and stops there. -/
example : follow 15000000 20760000 (markRate * 120) = 16999920 ∧ follow 15000000 15500000 (markRate * 120) = 15500000
    ∧ follow 15000000 9000000 (markRate * 60) = 14000040 := by decide +kernel

end Soon.Rumor
