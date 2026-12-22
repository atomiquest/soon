import Soon.Table
import Soon.Rumor

/-!
# S👀N as a perp: the whole game

`Soon/Rumor.lean` states the rules of one market (the SOON index: its bleed, its price line, its mark, its
status). This file puts many markets and the players' wallets together, the way `Soon/Game.lean` did for the
heat game, and reuses that file's engine-level pieces (seating an account, taking over a position, closing
every account, paying out).

- Every player has a **wallet** of free play money.
- Every market is a **table**: the market plus an engine of its own. Account 0 of that engine is the house
  LP; each player who joins gets the next account (a **seat**).
- A player moves money from the wallet into a table to trade there (isolated margin).
- **A trade** moves the players' net position along the house's line and costs what `Rumor.pay` says. The
  engine marks every position at the market's **mark**; the difference between what the new units are worth
  at the mark and what was paid is the trade's profit or loss, and it is the house's loss or profit.
- **A long** may use up to 3x: its equity, less its exit gap (what a sale of the whole position would lose
  against the mark), must cover a third of its notional when it is opened, checked at the lower of the mark
  and the price. When its equity at the mark falls under a sixth it is liquidated: its
  position is sold back to the house along the line, like any sale.
- **A short** must be `Rumor.covered`: worth at least zero even if the index goes to 100.
- A trade that only reduces a position is always allowed by the margin rule.
- **The floor under the shorts**: a sale that would leave the players net short with the price under 2.0
  (`Rumor.underFloor`) is refused, whoever makes it. A purchase, and a sale that leaves the players flat or
  net long, never is.
- **A liquidation at the floor** (`liquidateFloorG`): the long's whole position goes to the house, but only
  the part the floor lets through is sold along the line and paid for (`Rumor.sellable`). The rest is taken
  over for nothing, and the table counts those units (`floored`) so that the position the price is read from
  does not fall. A liquidation can then not take the price under the floor either.
- When a post is **ruled real**, everything settles at 100. When a market has **faded**, everything settles
  at its mark. Either way every player is paid what their account is worth, back into the wallet.
- The house is the mint, as before.

What is proven: every operation keeps `Conserved` (wallets + table vaults + burned = minted, exactly), and a
trade keeps the engine's balance sheet (`Inv`) exact at the mark.
-/

namespace Soon.RumorGame

open Soon
open Soon.Table (closeAt closeAt_inv playersNet sum_set addAccount addAccount_inv freshEngine freshEngine_inv realize realize_vault realize_inv
  takeOver takeOver_vault takeOver_inv closeAll closeAll_vault closeAll_inv payout paysFrom payAll payAll_sum
  total settledEngine deposit_vault closeAt_vault startBalance spotterBonus lpSeed sum_replicate)

/-- A long must hold a third of its notional to open (3x), and is liquidated under a sixth. -/
def initBps : Nat := 3334
def maintBps : Nat := 1667

/-- One market and its own engine. `seats[j]` is the player who holds engine account `j + 1`. -/
structure Table where
  market : Rumor.Market
  engine : Engine
  seats : List Nat
  settled : Bool
  /-- Units the house took over from liquidated longs at the floor without selling them along the line. The
  house holds them, but the price is read as if the players still did: see `net`. -/
  floored : Int := 0
deriving Repr

structure Game where
  wallets : List Nat
  tables : List Table
  /-- All play money ever created, and all ever destroyed. -/
  minted : Nat
  burned : Nat
deriving Repr

def vaults (ts : List Table) : Nat := (ts.map (·.engine.vault)).sum

/-- No play money appears or disappears unaccounted for. -/
def Conserved (g : Game) : Prop := g.wallets.sum + vaults g.tables + g.burned = g.minted

def empty : Game := ⟨[], [], 0, 0⟩

/-- The engine account a player holds at a table, if any. -/
def seatOf (t : Table) (p : Nat) : Option Nat := (t.seats.findIdx? (· == p)).map (· + 1)

/-- The net position the price is read from: what the players hold in total (the opposite of the house), plus
the units the house took over at the floor (`floored`), which the line goes on counting. With nothing taken
over it is what the players hold. -/
def net (t : Table) : Int := playersNet t.engine 0 + t.floored

/-- The price at a table right now. -/
def priceNow (t : Table) (now : Nat) : Nat := Rumor.priceAt t.market now (net t)

/-- A table that can still be traded at. -/
def Live (t : Table) : Prop := t.settled = false ∧ t.market.status = Rumor.Status.live

instance (t : Table) : Decidable (Live t) := by unfold Live; exact inferInstance

/-- **The exit gap** of a long of `pos` units, `t` seconds after its market opened: how much less a sale of
the whole position along the line fetches than the price of its last unit times its size. On a straight line
that is half the slope times the size squared, times the bleed; it does not depend on what other players
hold. Rounded up. The mark values a position at the price of the last unit, so a long's margin is measured
on its equity less this gap: otherwise a large position looks richer than any sale could make it. -/
def exitGap (c : Rumor.Curve) (t : Nat) (pos : Int) : Nat :=
  (Rumor.bleed c.half t * c.slope * (pos.natAbs * pos.natAbs)) / (2 * Rumor.unit * Rumor.unit * Rumor.unit) + 1

/-- A long's margin test at index `o`: its equity there, less the exit gap, covers `bps` of its notional. -/
def longOk (o bps gap : Nat) (a : Account) : Bool :=
  decide (a.pos.natAbs * o * bps + gap * 10000 * 1000000 ≤ (equityAt o a).toNat * 10000 * 1000000)
    && decide (0 ≤ equityAt o a)

/-- The margin rule for a seat, checked at index `oc`: a long needs initial margin there, after its exit gap;
a short or flat seat must be worth at least zero at 100. -/
def okSeat (oc gap : Nat) (a : Account) : Bool :=
  if 0 < a.pos then longOk oc initBps gap a else decide (0 ≤ equityAt Rumor.top a)

/-- Going from position `before` to `after` only reduces it: same side, no larger. -/
def Reduces (before after : Int) : Prop :=
  (0 ≤ after ∧ after ≤ before) ∨ (before ≤ after ∧ after ≤ 0)

instance (a b : Int) : Decidable (Reduces a b) := by unfold Reduces; exact inferInstance

/-! ## Operations -/

def addPlayer (g : Game) : Game :=
  { g with wallets := g.wallets ++ [startBalance], minted := g.minted + startBalance }

/-- Open a table for a post with the given line, and pay the spotter. -/
def openTable (g : Game) (now : Nat) (c : Rumor.Curve) (spotter : Nat) : Option Game :=
  match g.wallets[spotter]? with
  | none => none
  | some w => some { g with
      wallets := g.wallets.set spotter (w + spotterBonus)
      tables := g.tables ++ [⟨Rumor.openMarket c now, freshEngine, [], false, 0⟩]
      minted := g.minted + spotterBonus + lpSeed }

/-- Bring a table's market up to `now`: the mark follows the price, and the market fades if the price is at
or below 0.5. Every other operation reads the mark this leaves. -/
def syncG (g : Game) (now k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    if t.settled = false then
      some { g with tables := g.tables.set k { t with market := Rumor.touch t.market now (net t) } }
    else none

/-- Put `amt` into a table for player `p`: into their seat, or a new seat. -/
def fundTable (t : Table) (p amt : Nat) : Option Table :=
  match seatOf t p with
  | some i => (deposit t.engine i amt).map (fun e => { t with engine := e })
  | none => some { t with engine := addAccount t.engine amt, seats := t.seats ++ [p] }

/-- Move play money from a player's wallet into a live table. -/
def fund (g : Game) (p k amt : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    if amt ≤ w ∧ Live t then
      (fundTable t p amt).map (fun t' =>
        { g with wallets := g.wallets.set p (w - amt), tables := g.tables.set k t' })
    else none
  | _, _ => none

/-- Take free capital back out of a table, if the seat still meets the margin rule at the lower of the mark
and the price. -/
def defund (g : Game) (now p k amt : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    match seatOf t p with
    | none => none
    | some i =>
      let oc := min t.market.mark (priceNow t now)
      match withdraw t.engine i amt oc 0 with
      | none => none
      | some e =>
        match e.accounts[i]? with
        | none => none
        | some a =>
          if t.settled = false ∧ okSeat oc (exitGap t.market.curve (now - t.market.openedAt) a.pos) a = true then
            some { g with wallets := g.wallets.set p (w + amt), tables := g.tables.set k { t with engine := e } }
          else none
  | _, _ => none

/-- A player with no open position takes everything they have at a table back to their wallet. -/
def cashOut (g : Game) (p k : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    match seatOf t p with
    | none => none
    | some i =>
      match t.engine.accounts[i]? with
      | none => none
      | some a =>
        let o := t.market.mark
        if t.settled = false ∧ a.pos = 0 then
          match (closeAt t.engine i o).bind (realize · i) with
          | none => none
          | some e2 =>
            match e2.accounts[i]? with
            | none => none
            | some a2 =>
              (withdraw e2 i a2.capital o 0).map (fun e3 =>
                { g with wallets := g.wallets.set p (w + a2.capital),
                         tables := g.tables.set k { t with engine := e3 } })
        else none
  | _, _ => none

/-- An account settled to the mark `o`, with its position and its realized PnL then changed. -/
def moved (o : Nat) (a : Account) (dpos dpnl : Int) : Account :=
  { settle o a with pos := a.pos + dpos, pnl := (settle o a).pnl + dpnl }

/-- The engine side of a trade along the line: account `u` takes `size` from the LP and pays `paid` in all
(negative: receives). Both are settled to the mark `o` first. The new units are worth `o × size` at the mark;
what that is above or below `paid` is the trade's profit or loss, and the LP's loss or profit. No margin
check here: the game checks the seat afterwards. -/
def tradeCost (e : Engine) (u lp : Nat) (size paid : Int) (o : Nat) : Option Engine :=
  match e.accounts[u]?, e.accounts[lp]? with
  | some au, some al =>
    let tp := ((o : Int) * size).tdiv scale - paid
    if u ≠ lp then
      some { e with accounts := (e.accounts.set u (moved o au size tp)).set lp (moved o al (-size) (-tp)) }
    else none
  | _, _ => none

/-- A player trades against the house at a live table. The players' net position must stay on the line, and
a sale may not leave the players net short with the price under `Rumor.shortFloor` (`Rumor.underFloor`). The
seat must meet the margin rule afterwards, at the lower of the mark and the new price, unless the trade only
reduces its position. -/
def tradeG (g : Game) (now p k : Nat) (size : Int) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match seatOf t p with
    | none => none
    | some i =>
      match t.engine.accounts[i]? with
      | none => none
      | some a0 =>
        let n := net t
        if Live t ∧ Rumor.allowed t.market.curve (n + size)
            ∧ ¬ Rumor.underFloor t.market.curve (now - t.market.openedAt) n size then
          match tradeCost t.engine i 0 size (Rumor.pay t.market.curve (now - t.market.openedAt) n size)
              t.market.mark with
          | none => none
          | some e =>
            match e.accounts[i]? with
            | none => none
            | some a =>
              let oc := min t.market.mark (Rumor.priceAt t.market now (n + size))
              if Reduces a0.pos a.pos ∨ okSeat oc (exitGap t.market.curve (now - t.market.openedAt) a.pos) a = true then
                some { g with tables := g.tables.set k { t with engine := e } }
              else none
        else none

/-- Liquidate a long seat (engine account `i`, never the LP) that is under maintenance margin at the mark:
its whole position is sold back to the house **along the line**, for what `Rumor.pay` gives for that sale,
exactly as if the player had sold it; then any loss is paid from the seat's capital and any rest is written
off. A short is never liquidated: it posted the whole jump when it opened.

Selling along the line matters. Handing the position to the house at the mark would pay the seat the top
price for every unit, which is more than any sale could get, and a player could collect that difference by
being liquidated on purpose. -/
def liquidateG (g : Game) (now k i : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match t.engine.accounts[i]? with
    | none => none
    | some a =>
      let o := t.market.mark
      if Live t ∧ i ≠ 0 ∧ 0 < a.pos ∧
          longOk o maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos) (settle o a) = false then
        ((tradeCost t.engine i 0 (-a.pos)
            (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos)) o).bind (closeAt · i o)).map
          (fun e => { g with tables := g.tables.set k { t with engine := e } })
      else none

/-- **Liquidation with the floor**: what the game does to a long seat under maintenance margin. As in
`liquidateG`, the seat's whole position goes to the house at the mark and the seat is then closed. The
difference is what the seat is paid: `Rumor.pay` for selling only `Rumor.sellable` units along the line, the
part of the position a sale could move before the floor stops it. The rest is taken over by the house **for
nothing**, and counted in `floored`, so the net position the price is read from falls by the part sold and no
further. When the whole sale is not under the floor this is `liquidateG` exactly (`liquidateFloorG_plain`).

Why nothing, and not the floor price or the line's price for those units: any payment for units that leave
without moving the price can be collected again and again. One account buys just above the floor, another
sells the price back down to it, the first is liquidated and paid, and the price has not moved: the round can
be repeated, each time leaving one more short opened at about the floor for the house to pay as the index
bleeds. Paid nothing, a round costs the two accounts the fees and gains them nothing. So it is the liquidated
long that pays: it loses what the units under the floor would have fetched on the line, which is under
`shortFloor` a unit. The house pays nothing for them (`liquidateFloorG_equity`). -/
def liquidateFloorG (g : Game) (now k i : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match t.engine.accounts[i]? with
    | none => none
    | some a =>
      let o := t.market.mark
      if Live t ∧ i ≠ 0 ∧ 0 < a.pos ∧
          longOk o maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos) (settle o a) = false then
        ((tradeCost t.engine i 0 (-a.pos)
            (Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
              (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos))) o).bind
          (closeAt · i o)).map
          (fun e => { g with tables := g.tables.set k { t with
            engine := e
            floored := t.floored
              + (a.pos - Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos) } })
      else none

/-- Settle a table at index `o`: close every position there, pay every player what their account is worth,
and settle the difference with the mint. Refused if the table is already settled. -/
def settleTable (g : Game) (k o : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    if t.settled = false then
      match closeAll t.engine o t.engine.accounts.length with
      | none => none
      | some e =>
        let ps := paysFrom (e.accounts.drop 1) t.seats
        match payAll g.wallets ps with
        | none => none
        | some ws => some { g with
            wallets := ws
            tables := g.tables.set k { t with engine := settledEngine, settled := true }
            minted := g.minted + (total ps - e.vault)
            burned := g.burned + (e.vault - total ps) }
    else none

/-- The moderator rules a live table's post real: everything settles at 100. -/
def ruleG (g : Game) (k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match Rumor.ruleReal t.market with
    | none => none
    | some m => settleTable { g with tables := g.tables.set k { t with market := m } } k Rumor.top

/-- Close a table whose market has faded: everything settles at its mark. -/
def fadeG (g : Game) (k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t => if t.market.status = Rumor.Status.faded then settleTable g k t.market.mark else none

/-- An admin removes a market at any time: everything settles at the mark right now. -/
def voidTable (g : Game) (k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t => settleTable g k t.market.mark

/-- Start a new season: everyone back to the starting balance. Only when no table holds money. -/
def seasonReset (g : Game) : Option Game :=
  if vaults g.tables = 0 then
    some ⟨List.replicate g.wallets.length startBalance, [], g.wallets.length * startBalance, 0⟩
  else none

/-- What a player is worth right now: the wallet plus the value of every seat at its table's mark. -/
def worth (g : Game) (p : Nat) : Int :=
  (g.wallets[p]?.getD 0 : Nat) +
  (g.tables.map (fun t =>
    match seatOf t p with
    | none => (0 : Int)
    | some i => match t.engine.accounts[i]? with
      | none => 0
      | some a => max 0 (equityAt t.market.mark a))).sum

/-! ## Proofs -/

theorem vaults_set {ts : List Table} {k : Nat} {t : Table} (t' : Table) (h : ts[k]? = some t) :
    vaults (ts.set k t') + t.engine.vault = vaults ts + t'.engine.vault := by
  unfold vaults; rw [List.map_set]
  exact sum_set _ (by rw [List.getElem?_map, h]; rfl)

theorem vaults_append (ts : List Table) (t : Table) : vaults (ts ++ [t]) = vaults ts + t.engine.vault := by
  simp [vaults, List.sum_append]

theorem empty_conserved : Conserved empty := by simp [Conserved, empty, vaults]

theorem addPlayer_conserved {g : Game} (h : Conserved g) : Conserved (addPlayer g) := by
  simp only [Conserved, addPlayer] at h ⊢; simp [List.sum_append]; omega

theorem openTable_conserved {g g' : Game} {now : Nat} {c : Rumor.Curve} {s : Nat}
    (h : openTable g now c s = some g') (hc : Conserved g) : Conserved g' := by
  unfold openTable at h; split at h
  · cases h
  · rename_i w hw; cases h
    simp only [Conserved] at hc ⊢
    have := sum_set (w + spotterBonus) hw
    rw [vaults_append]; simp [freshEngine]; omega

/-- Replacing a table's engine by one with the same vault, or changing only its market, keeps the books. -/
theorem set_same_vault {g : Game} {k : Nat} {t t' : Table} (ht : g.tables[k]? = some t)
    (hv : t'.engine.vault = t.engine.vault) (hc : Conserved g) :
    Conserved { g with tables := g.tables.set k t' } := by
  simp only [Conserved] at hc ⊢
  have := vaults_set t' ht; omega

theorem syncG_conserved {g g' : Game} {now k : Nat} (h : syncG g now k = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold syncG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h; exact set_same_vault ht rfl hc
    · cases h

theorem fundTable_vault {t t' : Table} {p amt : Nat} (h : fundTable t p amt = some t') :
    t'.engine.vault = t.engine.vault + amt := by
  unfold fundTable at h; split at h
  · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h; exact deposit_vault hd
  · cases h; rfl

/-- Funding a table keeps its engine's balance sheet exact, at any index. -/
theorem fundTable_inv {t t' : Table} {p amt o : Nat} (h : fundTable t p amt = some t')
    (hi : Inv o t.engine) : Inv o t'.engine := by
  unfold fundTable at h; split at h
  · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h; exact deposit_inv hd hi
  · cases h; exact addAccount_inv amt hi

theorem fund_conserved {g g' : Game} {p k amt : Nat} (h : fund g p k amt = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold fund at h; split at h
  · rename_i w t hw ht; split at h
    · rename_i hcond
      obtain ⟨t', hf, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Conserved] at hc ⊢
      have h1 := sum_set (w - amt) hw
      have h2 := vaults_set t' ht
      have h3 := fundTable_vault hf
      omega
    · cases h
  · cases h

theorem defund_conserved {g g' : Game} {now p k amt : Nat} (h : defund g now p k amt = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold defund at h; split at h
  · rename_i w t hw ht; split at h
    · cases h
    · rename_i i hi; simp only at h; split at h
      · cases h
      · rename_i e hd; split at h
        · cases h
        · split at h
          · cases h
            obtain ⟨a, _, _, hv⟩ := withdraw_le_capital hd
            simp only [Conserved] at hc ⊢
            have h1 := sum_set (w + amt) hw
            have h2 := vaults_set { t with engine := e } ht
            simp at h2; omega
          · cases h
  · cases h

theorem cashOut_conserved {g g' : Game} {p k : Nat} (h : cashOut g p k = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold cashOut at h; split at h
  · rename_i w t hw ht; split at h
    · cases h
    · rename_i i hi; split at h
      · cases h
      · rename_i a ha; simp only at h; split at h
        · split at h
          · cases h
          · rename_i e2 he2; split at h
            · cases h
            · rename_i a2 ha2
              obtain ⟨e3, hd, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp he2
              obtain ⟨_, _, _, hv⟩ := withdraw_le_capital hd
              have hv1 := closeAt_vault h1
              have hv2 := realize_vault h2
              simp only [Conserved] at hc ⊢
              have s1 := sum_set (w + a2.capital) hw
              have s2 := vaults_set { t with engine := e3 } ht
              simp at s2; omega
        · cases h
  · cases h

/-- The exit gap is what it claims to be. Selling `p` units from net position `n` covers an area that falls
short of "the level at `n`, times `p`" by exactly the slope times `p` squared (all in the doubled units of
`Rumor.area2`). Scaled by the bleed and divided by `2 × unit³`, that shortfall is the `exitGap`. So a long
whose equity at the price covers its gap is not valued above what selling it would fetch, before the fee. -/
theorem exitGap_exact (c : Rumor.Curve) (n p : Int) :
    2 * Rumor.levelE c n * p = -(Rumor.area2 c n (-p)) + (c.slope : Int) * (p * p) := by
  unfold Rumor.area2 Rumor.levelE
  generalize (c.opening : Int) = a
  generalize (Rumor.unit : Int) = u
  generalize (c.slope : Int) = sl
  grind

theorem tradeCost_vault {e e' : Engine} {u lp : Nat} {size paid : Int} {o : Nat}
    (h : tradeCost e u lp size paid o = some e') : e'.vault = e.vault := by
  unfold tradeCost at h; split at h
  · simp only at h; split at h <;> cases h; rfl
  · cases h

/-- **A trade keeps the engine's balance sheet exact at the mark**, whatever was paid: what the player gains
against the mark is exactly what the house loses. -/
theorem tradeCost_inv {e e' : Engine} {u lp : Nat} {size paid : Int} {o : Nat}
    (h : tradeCost e u lp size paid o = some e') (hi : Inv o e) : Inv o e' := by
  unfold tradeCost at h; split at h
  · rename_i au al hu hl; simp only at h; split at h
    · rename_i hne; cases h
      have hl' : (e.accounts.set u (moved o au size (((o : Int) * size).tdiv scale - paid)))[lp]? = some al := by
        rw [List.getElem?_set_ne hne]; exact hl
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ hu]
      simp [moved, equityAt, settle, markPnl_self] at hi ⊢; omega
    · cases h
  · cases h

/-- A trade moves exactly `size` from the house to the player: net open interest is unchanged. -/
theorem tradeCost_netPos {e e' : Engine} {u lp : Nat} {size paid : Int} {o : Nat}
    (h : tradeCost e u lp size paid o = some e') : netPos e' = netPos e := by
  unfold tradeCost at h; split at h
  · rename_i au al hu hl; simp only at h; split at h
    · rename_i hne; cases h
      have hl' : (e.accounts.set u (moved o au size (((o : Int) * size).tdiv scale - paid)))[lp]? = some al := by
        rw [List.getElem?_set_ne hne]; exact hl
      simp only [netPos]
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ hu]
      simp [moved, settle]; omega
    · cases h
  · cases h

theorem tradeG_conserved {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold tradeG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i i hi; split at h
      · cases h
      · rename_i a0 ha0; simp only at h; split at h
        · split at h
          · cases h
          · rename_i e he; split at h
            · cases h
            · split at h
              · cases h; exact set_same_vault ht (tradeCost_vault he) hc
              · cases h
        · cases h

theorem liquidateG_conserved {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold liquidateG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · simp only at h; split at h
      · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
        exact set_same_vault ht (by rw [closeAt_vault h2, tradeCost_vault h1]) hc
      · cases h

theorem liquidateFloorG_conserved {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold liquidateFloorG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · simp only at h; split at h
      · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
        exact set_same_vault ht (by rw [closeAt_vault h2, tradeCost_vault h1]) hc
      · cases h

theorem settleTable_conserved {g g' : Game} {k o : Nat} (h : settleTable g k o = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold settleTable at h; split at h
  · cases h
  · rename_i t ht; split at h
    · split at h
      · cases h
      · rename_i e he; simp only at h; split at h
        · cases h
        · rename_i ws hws; cases h
          simp only [Conserved] at hc ⊢
          have h1 := payAll_sum hws
          have h2 := vaults_set { t with engine := settledEngine, settled := true } ht
          have h3 := closeAll_vault he
          change _ + _ = _ + 0 at h2; omega
    · cases h

theorem ruleG_conserved {g g' : Game} {k : Nat} (h : ruleG g k = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold ruleG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · exact settleTable_conserved h (set_same_vault ht rfl hc)

theorem fadeG_conserved {g g' : Game} {k : Nat} (h : fadeG g k = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold fadeG at h; split at h
  · cases h
  · split at h
    · exact settleTable_conserved h hc
    · cases h

theorem voidTable_conserved {g g' : Game} {k : Nat} (h : voidTable g k = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold voidTable at h; split at h
  · cases h
  · exact settleTable_conserved h hc

/-- A settled table stays settled: it cannot be ruled, closed, removed or paid out a second time. -/
theorem settle_once {g : Game} {k : Nat} {t : Table} (ht : g.tables[k]? = some t) (hs : t.settled = true)
    (o : Nat) : settleTable g k o = none := by
  simp [settleTable, ht, hs]

/-- Only a live market can be ruled real: a faded one, or one already ruled, is refused. -/
theorem ruleG_live {g g' : Game} {k : Nat} {t : Table} (ht : g.tables[k]? = some t)
    (h : ruleG g k = some g') : t.market.status = Rumor.Status.live := by
  unfold ruleG at h; rw [ht] at h
  cases hs : t.market.status with
  | live => rfl
  | real => simp [Rumor.ruleReal, hs] at h
  | faded => simp [Rumor.ruleReal, hs] at h

theorem seasonReset_conserved {g g' : Game} (h : seasonReset g = some g') : Conserved g' := by
  unfold seasonReset at h; split at h
  · cases h; simp [Conserved, vaults]
  · cases h

end Soon.RumorGame
