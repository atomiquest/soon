import Soon.Court
import Soon.RumorGameProofs

/-!
# The tick, and a ruling, in the engine's own order

Issue #177. Until now the `soon-perp` binary (`SoonPerp.lean`, tested, not proven) put a tick together itself:
bring the market up to `now`, liquidate, and settle the market if it had faded. It decided "has it faded" from
the state **before** the liquidations, and a ruling did not liquidate at all. A fuzzer through the binary found
what follows from each (pull request 165):

1. A liquidation is a sale. It can take the price to 0.5 or under. The market then stayed live, refusing every
   trade, until the next tick.
2. A long already under its maintenance margin, not yet reached by a tick, was paid in full at 100 if a ruling
   came first.

This file states the order once, as definitions with theorems, and the binary only calls it:

- `prepG`: one market brought to `now`: sync, liquidate every long under maintenance margin (`sweepG`, through
  `liquidateFloorG`), then sync again, so that whether the market has faded is read from the state **after**
  the liquidations. The second sync is at the same moment as the first, so it does not move the mark.
- `tickMarket`: `prepG`, then an unchallenged claim whose window has passed stands, or else the market is
  settled if it has faded. `tickAll`: every unsettled market, in order.
- `ruleAt`: a ruling at `now` is `prepG` and then the ruling. If `prepG` fades the market the ruling is
  refused, as it is for any market that has ended.

No definition in `Soon/RumorGame.lean` or `Soon/Court.lean` is changed: this file only composes them.

What is proven, in the game's words:

- `tick_live_above_half`: after a tick, every market that is still live has its price above 0.5.
- `prepG_margined`: in the state a ruling is applied to, every long holds its maintenance margin.
  `sweepG_flat`: a long that did not, when the market was brought to `now`, has no position left.
  `ruleAt_margined`, `tickMarket_upheld_margined`: a moderator's ruling, and a claim that stands in a tick, are
  the game's `ruleG` applied to exactly that state.
- `tickMarket_conserved`, `tickAll_conserved`, `ruleAt_conserved` and the `_balanced` three: the ledger and
  the court's bonds, as for every other operation.

Not proven here: the market's balance sheet (`Inv`) across a whole tick. Each liquidation inside it keeps it
at the mark (`liquidateFloorG_inv`); the sync that moves the mark is the step nothing is proven about, as
before (`PROOFS.md`, "Books that balance after the mark moves").
-/

namespace Soon.Tick

open Soon Soon.RumorGame
open Soon.Court (Court)

/-! ## Small facts about the pieces -/

/-- With no step allowed, the mark stays where it is. -/
theorem follow_idle (mark target : Nat) : Rumor.follow mark target 0 = mark := by
  unfold Rumor.follow; split <;> omega

/-- A market that is live after being brought to `now` has had its mark moved at `now` or later. -/
theorem touch_markAt {m : Rumor.Market} {now : Nat} {net : Int}
    (h : (Rumor.touch m now net).status = Rumor.Status.live) : now ≤ (Rumor.touch m now net).markAt := by
  have hl := Rumor.touch_status m now net h
  have e : (Rumor.touch m now net).markAt = max m.markAt now := by unfold Rumor.touch; rw [hl]
  rw [e]; exact Nat.le_max_right _ _

/-- **Bringing a market to a moment it has already been brought to does not move its mark.** -/
theorem touch_mark_idle {m : Rumor.Market} {now : Nat} (net : Int) (h : now ≤ m.markAt) :
    (Rumor.touch m now net).mark = m.mark := by
  cases hs : m.status with
  | live =>
    have e : (Rumor.touch m now net).mark
        = Rumor.follow m.mark (Rumor.priceAt m now net) (Rumor.markRate * (now - m.markAt)) := by
      unfold Rumor.touch; rw [hs]
    rw [e, Nat.sub_eq_zero_of_le h, Nat.mul_zero]; exact follow_idle _ _
  | real => rw [Rumor.touch_not_live (by rw [hs]; decide)]
  | faded => rw [Rumor.touch_not_live (by rw [hs]; decide)]

theorem tradeCost_length {e e' : Engine} {u lp : Nat} {size paid : Int} {o : Nat}
    (h : tradeCost e u lp size paid o = some e') : e'.accounts.length = e.accounts.length := by
  unfold tradeCost at h; split at h
  · simp only at h; split at h
    · cases h; simp
    · cases h
  · cases h

theorem closeAt_length {e e' : Engine} {i o : Nat} (h : Table.closeAt e i o = some e') :
    e'.accounts.length = e.accounts.length := by
  unfold Table.closeAt at h; split at h
  · cases h
  · simp only at h; split at h <;> (cases h; simp)

/-- A sale to the house goes through whenever both accounts exist and are different. -/
theorem tradeCost_isSome {e : Engine} {u lp : Nat} {au al : Account} (size paid : Int) (o : Nat)
    (hu : e.accounts[u]? = some au) (hl : e.accounts[lp]? = some al) (hne : u ≠ lp) :
    ∃ e', tradeCost e u lp size paid o = some e' := by
  simp [tradeCost, hu, hl, hne]

/-- Closing an account that exists always goes through. -/
theorem closeAt_isSome {e : Engine} {i : Nat} {a : Account} (o : Nat) (h : e.accounts[i]? = some a) :
    ∃ e', Table.closeAt e i o = some e' := by
  unfold Table.closeAt; rw [h]; simp only; split <;> exact ⟨_, rfl⟩

theorem syncG_eq {g : Game} {now k : Nat} {t : Table} (ht : g.tables[k]? = some t) (hs : t.settled = false) :
    syncG g now k
      = some { g with tables := g.tables.set k { t with market := Rumor.touch t.market now (net t) } } := by
  simp [syncG, ht, hs]

/-! ## One long, under its margin or not -/

/-- Seat `i` is not a long under maintenance margin at the mark: the test `liquidateFloorG` makes, passed. -/
def Margined (t : Table) (now i : Nat) : Prop :=
  ∀ a, t.engine.accounts[i]? = some a → 0 < a.pos →
    longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
      (settle t.market.mark a) = true

/-- Account `i` after some liquidations: it has no position, or it is exactly as it was. -/
def Kept (t t' : Table) (i : Nat) : Prop :=
  (∀ a', t'.engine.accounts[i]? = some a' → a'.pos = 0) ∨ t'.engine.accounts[i]? = t.engine.accounts[i]?

theorem kept_trans {t t1 t' : Table} {i : Nat} (h1 : Kept t t1 i) (h2 : Kept t1 t' i) : Kept t t' i := by
  rcases h2 with f | s
  · exact Or.inl f
  · rcases h1 with f | s1
    · exact Or.inl (fun a' ha' => f a' (by rw [← s]; exact ha'))
    · exact Or.inr (by rw [s, s1])

/-- What one liquidation changes: the seat it liquidates is left with no position; no other seat changes; the
market, the table's status, the number of accounts and every other table are as they were. -/
theorem liquidateFloorG_frame {g g' : Game} {now k j : Nat} (h : liquidateFloorG g now k j = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t'.market = t.market ∧ t'.settled = t.settled
      ∧ t'.engine.accounts.length = t.engine.accounts.length
      ∧ (∀ a', t'.engine.accounts[j]? = some a' → a'.pos = 0)
      ∧ (∀ i, i ≠ j → i ≠ 0 → t'.engine.accounts[i]? = t.engine.accounts[i]?)
      ∧ (∀ m, m ≠ k → g'.tables[m]? = g.tables[m]?) ∧ g'.tables.length = g.tables.length := by
  obtain ⟨t, a, e1, e2, ht, ha, _, hj0, _, _, h1, h2, rfl⟩ := liquidateFloorG_some h
  obtain ⟨au, al, hu, hl, _, hu', hl', hrest⟩ := tradeCost_some h1
  obtain ⟨a', ha', hp, _, _⟩ := Table.closeAt_flat h2
  refine ⟨t, _, ht, tables_set_self ht _, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show e2.accounts.length = _
    rw [closeAt_length h2, tradeCost_length h1]
  · intro b hb
    have hb' : e2.accounts[j]? = some b := hb
    rw [ha'] at hb'; cases hb'; exact hp
  · intro i hij hi0
    show e2.accounts[i]? = _
    rw [closeAt_other h2 hij, hrest i hij hi0]
  · intro m hm; exact List.getElem?_set_ne (Ne.symm hm)
  · simp

/-- **A long seat that `liquidateFloorG` refuses to liquidate holds its maintenance margin.** At a live table,
for a seat that is not the house and is long, the only thing that stops a liquidation is passing the test. -/
theorem liquidateFloorG_none {g : Game} {now k j : Nat} {t : Table} {a : Account}
    (h : liquidateFloorG g now k j = none) (ht : g.tables[k]? = some t) (hl : Live t) (hj : j ≠ 0)
    (ha : t.engine.accounts[j]? = some a) (hp : 0 < a.pos) :
    longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
      (settle t.market.mark a) = true := by
  cases hok : longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
      (settle t.market.mark a) with
  | true => rfl
  | false =>
    exfalso
    have hlt : j < t.engine.accounts.length := by
      rcases Nat.lt_or_ge j t.engine.accounts.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at ha; cases ha
    have hal : t.engine.accounts[0]? = some (t.engine.accounts[0]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    obtain ⟨e1, he1⟩ := tradeCost_isSome (-a.pos)
      (Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
        (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos))) t.market.mark ha hal hj
    obtain ⟨_, _, _, _, _, hu', _, _⟩ := tradeCost_some he1
    obtain ⟨e2, he2⟩ := closeAt_isSome t.market.mark hu'
    unfold liquidateFloorG at h
    simp only [ht, ha] at h
    split at h
    · simp [he1, he2] at h
    · rename_i hn; exact hn ⟨hl, hj, hp, hok⟩

/-! ## The sweep -/

/-- Liquidate the accounts in `is`, in order, at table `k`. An account that cannot be liquidated (the house,
a short, a long that holds its margin) is passed over. Returns the game and the accounts liquidated. -/
def sweepList (now k : Nat) : Game → List Nat → Game × List Nat
  | g, [] => (g, [])
  | g, i :: rest =>
    match liquidateFloorG g now k i with
    | some g' => ((sweepList now k g' rest).1, i :: (sweepList now k g' rest).2)
    | none => sweepList now k g rest

/-- **The sweep**: liquidate every long under maintenance margin at table `k`, each with the floor
(`liquidateFloorG`). Every account of the table's engine is looked at once, in order. -/
def sweepG (g : Game) (now k : Nat) : Game × List Nat :=
  match g.tables[k]? with
  | none => (g, [])
  | some t => sweepList now k g (List.range t.engine.accounts.length)

theorem sweepList_spec (now k : Nat) : ∀ (is : List Nat) (g : Game) (t : Table), g.tables[k]? = some t →
    ∃ t', (sweepList now k g is).1.tables[k]? = some t' ∧ t'.market = t.market ∧ t'.settled = t.settled
      ∧ t'.engine.accounts.length = t.engine.accounts.length
      ∧ (∀ i, i ≠ 0 → Kept t t' i)
      ∧ (Live t → ∀ i ∈ is, i ≠ 0 → Margined t' now i)
      ∧ (∀ m, m ≠ k → (sweepList now k g is).1.tables[m]? = g.tables[m]?)
      ∧ (sweepList now k g is).1.tables.length = g.tables.length
  | [], g, t, ht =>
    ⟨t, ht, rfl, rfl, rfl, fun _ _ => Or.inr rfl, fun _ _ h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl⟩
  | j :: rest, g, t, ht => by
    cases hliq : liquidateFloorG g now k j with
    | some g1 =>
      obtain ⟨t0, t1, ht0, ht1, hm1, hs1, hlen1, hflat, hsame, hfr1, htl1⟩ := liquidateFloorG_frame hliq
      rw [ht] at ht0; cases ht0
      obtain ⟨t', ht', hm, hs, hlen, hk, hS, hfr, htl⟩ := sweepList_spec now k rest g1 t1 ht1
      have e : (sweepList now k g (j :: rest)).1 = (sweepList now k g1 rest).1 := by simp [sweepList, hliq]
      rw [e]
      have hk1 : ∀ i, i ≠ 0 → Kept t t1 i := fun i hi0 => by
        by_cases hij : i = j
        · rw [hij]; exact Or.inl hflat
        · exact Or.inr (hsame i hij hi0)
      refine ⟨t', ht', hm.trans hm1, hs.trans hs1, hlen.trans hlen1,
        fun i hi0 => kept_trans (hk1 i hi0) (hk i hi0), ?_, fun m hmk => (hfr m hmk).trans (hfr1 m hmk),
        htl.trans htl1⟩
      intro hl i hi hi0
      have hl1 : Live t1 := ⟨by rw [hs1]; exact hl.1, by rw [hm1]; exact hl.2⟩
      rcases List.mem_cons.mp hi with hij | hr
      · -- the seat just liquidated: it has no position in `t1`, so none after the rest
        intro a ha hpos
        have hflat' : ∀ a', t1.engine.accounts[i]? = some a' → a'.pos = 0 := by rw [hij]; exact hflat
        rcases hk i hi0 with f | s
        · have := f a ha; omega
        · have := hflat' a (by rw [← s]; exact ha); omega
      · exact hS hl1 i hr hi0
    | none =>
      obtain ⟨t', ht', hm, hs, hlen, hk, hS, hfr, htl⟩ := sweepList_spec now k rest g t ht
      have e : (sweepList now k g (j :: rest)).1 = (sweepList now k g rest).1 := by simp [sweepList, hliq]
      rw [e]
      refine ⟨t', ht', hm, hs, hlen, hk, ?_, hfr, htl⟩
      intro hl i hi hi0
      rcases List.mem_cons.mp hi with hij | hr
      · -- the seat was passed over: it held its margin, and it is flat or unchanged after the rest
        have hmi : Margined t now i := by
          rw [hij]; exact fun a ha hp => liquidateFloorG_none hliq ht hl (by rw [← hij]; exact hi0) ha hp
        intro a ha hpos
        rcases hk i hi0 with f | s
        · have := f a ha; omega
        · rw [hm]; exact hmi a (by rw [← s]; exact ha) hpos
      · exact hS hl i hr hi0

/-- What the sweep leaves at its table: the same market and status; every seat flat or untouched; and, at a
live table, **no long under maintenance margin**. Other tables are untouched. -/
theorem sweepG_spec {g : Game} {now k : Nat} {t : Table} (ht : g.tables[k]? = some t) :
    ∃ t', (sweepG g now k).1.tables[k]? = some t' ∧ t'.market = t.market ∧ t'.settled = t.settled
      ∧ (∀ i, i ≠ 0 → Kept t t' i)
      ∧ (Live t → ∀ i, i ≠ 0 → Margined t' now i)
      ∧ (∀ m, m ≠ k → (sweepG g now k).1.tables[m]? = g.tables[m]?)
      ∧ (sweepG g now k).1.tables.length = g.tables.length := by
  have e : sweepG g now k = sweepList now k g (List.range t.engine.accounts.length) := by simp [sweepG, ht]
  rw [e]
  obtain ⟨t', ht', hm, hs, hlen, hk, hS, hfr, htl⟩ :=
    sweepList_spec now k (List.range t.engine.accounts.length) g t ht
  refine ⟨t', ht', hm, hs, hk, ?_, hfr, htl⟩
  intro hl i hi0 a ha hpos
  have hlt : i < t'.engine.accounts.length := by
    rcases Nat.lt_or_ge i t'.engine.accounts.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at ha; cases ha
  exact hS hl i (List.mem_range.mpr (by omega)) hi0 a ha hpos

/-- **A long under its maintenance margin does not survive the sweep.** At a live table, a seat that is long
and fails the margin test at the mark has no position once the sweep is done. -/
theorem sweepG_flat {g : Game} {now k i : Nat} {t : Table} {a : Account} (ht : g.tables[k]? = some t)
    (hl : Live t) (hi : i ≠ 0) (ha : t.engine.accounts[i]? = some a) (hp : 0 < a.pos)
    (hbad : longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
      (settle t.market.mark a) = false) :
    ∃ t', (sweepG g now k).1.tables[k]? = some t' ∧ ∀ a', t'.engine.accounts[i]? = some a' → a'.pos = 0 := by
  obtain ⟨t', ht', hm, _, hk, hS, _, _⟩ := sweepG_spec (now := now) ht
  refine ⟨t', ht', ?_⟩
  rcases hk i hi with f | s
  · exact f
  · exfalso
    have := hS hl i hi a (by rw [s]; exact ha) hp
    rw [hm, hbad] at this; cases this

theorem sweepList_conserved (now k : Nat) : ∀ (is : List Nat) (g : Game), Conserved g →
    Conserved (sweepList now k g is).1
  | [], _, hc => hc
  | j :: rest, g, hc => by
    cases hliq : liquidateFloorG g now k j with
    | some g1 =>
      have e : (sweepList now k g (j :: rest)).1 = (sweepList now k g1 rest).1 := by simp [sweepList, hliq]
      rw [e]; exact sweepList_conserved now k rest g1 (liquidateFloorG_conserved hliq hc)
    | none =>
      have e : (sweepList now k g (j :: rest)).1 = (sweepList now k g rest).1 := by simp [sweepList, hliq]
      rw [e]; exact sweepList_conserved now k rest g hc

theorem sweepG_conserved {g : Game} (now k : Nat) (hc : Conserved g) : Conserved (sweepG g now k).1 := by
  unfold sweepG; split
  · exact hc
  · exact sweepList_conserved now k _ g hc

/-! ## One market brought to `now` -/

/-- **One market brought to `now`**: sync, liquidate every long under maintenance margin, sync again. The
second sync is what makes "has it faded" a fact about the state after the liquidations. Returns the game and
the accounts liquidated. A table that is settled, or does not exist, is left as it is. -/
def prepG (g : Game) (now k : Nat) : Game × List Nat :=
  let s := sweepG ((syncG g now k).getD g) now k
  ((syncG s.1 now k).getD s.1, s.2)

theorem getD_conserved {g : Game} {r : Option Game} (hc : Conserved g) (h : ∀ g', r = some g' → Conserved g') :
    Conserved (r.getD g) := by
  cases r with
  | none => exact hc
  | some g' => exact h g' rfl

theorem prepG_conserved {g : Game} (now k : Nat) (hc : Conserved g) : Conserved (prepG g now k).1 := by
  unfold prepG
  have h1 : Conserved ((syncG g now k).getD g) := getD_conserved hc (fun _ h => syncG_conserved h hc)
  have h2 := sweepG_conserved now k h1
  exact getD_conserved h2 (fun _ h => syncG_conserved h h2)

/-- **After a market is brought to `now`, if it is still live its price is above 0.5.** The liquidations are
done by then: a sale that took the price to 0.5 or under has been seen. -/
theorem prepG_live {g : Game} {now k : Nat} {t' : Table} (ht : (prepG g now k).1.tables[k]? = some t')
    (hl : Live t') : Rumor.fadedAt < priceNow t' now := by
  unfold prepG at ht
  simp only at ht
  generalize (sweepG ((syncG g now k).getD g) now k).1 = S at ht
  cases hs : syncG S now k with
  | some g3 =>
    rw [hs] at ht
    exact (syncG_live hs ht hl.2).1
  | none =>
    rw [hs] at ht
    have ht' : S.tables[k]? = some t' := ht
    simp [syncG, ht', hl.1] at hs

/-- Other tables are untouched by bringing one to `now`, and no table appears or disappears. -/
theorem prepG_frame (g : Game) (now k : Nat) :
    (∀ m, m ≠ k → (prepG g now k).1.tables[m]? = g.tables[m]?)
      ∧ (prepG g now k).1.tables.length = g.tables.length := by
  have sync_frame : ∀ (g0 : Game), (∀ m, m ≠ k → ((syncG g0 now k).getD g0).tables[m]? = g0.tables[m]?)
      ∧ ((syncG g0 now k).getD g0).tables.length = g0.tables.length := by
    intro g0
    cases h : syncG g0 now k with
    | none => exact ⟨fun _ _ => rfl, rfl⟩
    | some g1 =>
      unfold syncG at h; split at h
      · cases h
      · split at h
        · cases h; exact ⟨fun m hm => List.getElem?_set_ne (Ne.symm hm), by simp⟩
        · cases h
  have sweep_frame : ∀ (g0 : Game), (∀ m, m ≠ k → (sweepG g0 now k).1.tables[m]? = g0.tables[m]?)
      ∧ (sweepG g0 now k).1.tables.length = g0.tables.length := by
    intro g0
    cases h : g0.tables[k]? with
    | none => simp [sweepG, h]
    | some t => obtain ⟨_, _, _, _, _, _, hfr, htl⟩ := sweepG_spec (now := now) h; exact ⟨hfr, htl⟩
  unfold prepG
  have a := sync_frame g
  have b := sweep_frame ((syncG g now k).getD g)
  have c := sync_frame (sweepG ((syncG g now k).getD g) now k).1
  exact ⟨fun m hm => ((c.1 m hm).trans (b.1 m hm)).trans (a.1 m hm), (c.2.trans b.2).trans a.2⟩

/-- **After a market is brought to `now`, if it is still live, every long there holds its maintenance
margin.** This is the state a ruling is applied to (`ruleAt`, `tickMarket`). -/
theorem prepG_margined {g : Game} {now k : Nat} {t2 : Table} (ht2 : (prepG g now k).1.tables[k]? = some t2)
    (hl : Live t2) : ∀ i, i ≠ 0 → Margined t2 now i := by
  cases ht0 : g.tables[k]? with
  | none =>
    exfalso
    have e : (prepG g now k).1 = g := by simp [prepG, sweepG, syncG, ht0]
    rw [e, ht0] at ht2; cases ht2
  | some t0 =>
    cases hset : t0.settled with
    | true =>
      exfalso
      have e1 : (syncG g now k).getD g = g := by simp [syncG, ht0, hset]
      obtain ⟨ts, hts, _, hss, _⟩ := sweepG_spec (now := now) ht0
      have e2 : (syncG (sweepG g now k).1 now k).getD (sweepG g now k).1 = (sweepG g now k).1 := by
        simp [syncG, hts, hss, hset]
      have e : (prepG g now k).1 = (sweepG g now k).1 := by
        show (syncG (sweepG ((syncG g now k).getD g) now k).1 now k).getD _ = _
        rw [e1, e2]
      rw [e, hts] at ht2; cases ht2
      have := hl.1; rw [hss, hset] at this; cases this
    | false =>
      have e1 : (syncG g now k).getD g
          = { g with tables := g.tables.set k { t0 with market := Rumor.touch t0.market now (net t0) } } := by
        rw [syncG_eq ht0 hset]; rfl
      have ht1 := tables_set_self (g := g) ht0 { t0 with market := Rumor.touch t0.market now (net t0) }
      obtain ⟨ts, hts, hms, hss, _, hS, _, _⟩ := sweepG_spec
        (g := { g with tables := g.tables.set k { t0 with market := Rumor.touch t0.market now (net t0) } })
        (now := now) ht1
      have hsets : ts.settled = false := hss.trans hset
      have e : (prepG g now k).1 = { (sweepG ((syncG g now k).getD g) now k).1 with
          tables := (sweepG ((syncG g now k).getD g) now k).1.tables.set k
            { ts with market := Rumor.touch ts.market now (net ts) } } := by
        show (syncG (sweepG ((syncG g now k).getD g) now k).1 now k).getD _ = _
        rw [e1, syncG_eq hts hsets]; rfl
      rw [e] at ht2
      have ht2' : ((sweepG ((syncG g now k).getD g) now k).1.tables.set k
          { ts with market := Rumor.touch ts.market now (net ts) })[k]? = some t2 := ht2
      rw [e1] at ht2'
      rw [tables_set_self hts] at ht2'
      cases ht2'
      -- `t2` is the swept table with its market brought to `now` once more
      have hlive_s : ts.market.status = Rumor.Status.live := Rumor.touch_status _ _ _ hl.2
      have hl1 : Live { t0 with market := Rumor.touch t0.market now (net t0) } :=
        ⟨hset, by rw [← hms]; exact hlive_s⟩
      have hge : now ≤ ts.market.markAt := by rw [hms]; exact touch_markAt hl1.2
      have hmark := touch_mark_idle (net ts) hge
      have hc := Rumor.touch_curve ts.market now (net ts)
      intro i hi0 a ha hpos
      have hok := hS hl1 i hi0 a ha hpos
      show longOk (Rumor.touch ts.market now (net ts)).mark maintBps
        (exitGap (Rumor.touch ts.market now (net ts)).curve
          (now - (Rumor.touch ts.market now (net ts)).openedAt) a.pos)
        (settle (Rumor.touch ts.market now (net ts)).mark a) = true
      rw [hmark, hc.1, hc.2]; exact hok

/-! ## What settling and ruling do to the tables -/

theorem settleTable_tables {g g' : Game} {k o : Nat} (h : settleTable g k o = some g') :
    (∃ t', g'.tables[k]? = some t' ∧ t'.settled = true)
      ∧ (∀ m, m ≠ k → g'.tables[m]? = g.tables[m]?) ∧ g'.tables.length = g.tables.length := by
  unfold settleTable at h; split at h
  · cases h
  · rename_i t ht; split at h
    · split at h
      · cases h
      · simp only at h; split at h
        · cases h
        · cases h
          exact ⟨⟨_, tables_set_self ht _, rfl⟩, fun m hm => List.getElem?_set_ne (Ne.symm hm), by simp⟩
    · cases h

theorem fadeG_tables {g g' : Game} {k : Nat} (h : fadeG g k = some g') :
    (∃ t', g'.tables[k]? = some t' ∧ t'.settled = true)
      ∧ (∀ m, m ≠ k → g'.tables[m]? = g.tables[m]?) ∧ g'.tables.length = g.tables.length := by
  unfold fadeG at h; split at h
  · cases h
  · split at h
    · exact settleTable_tables h
    · cases h

/-- A ruling that goes through was made on a live, unsettled table, and leaves it settled; no other table
changes. -/
theorem ruleG_tables {g g' : Game} {k : Nat} (h : ruleG g k = some g') :
    (∃ t, g.tables[k]? = some t ∧ Live t) ∧ (∃ t', g'.tables[k]? = some t' ∧ t'.settled = true)
      ∧ (∀ m, m ≠ k → g'.tables[m]? = g.tables[m]?) ∧ g'.tables.length = g.tables.length := by
  have h0 := h
  unfold ruleG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i m hm
      have hk := tables_set_self (g := g) ht { t with market := m }
      have hset : t.settled = false := by
        cases hs : t.settled with
        | false => rfl
        | true =>
          rw [settle_once (g := { g with tables := g.tables.set k { t with market := m } }) hk hs] at h
          cases h
      obtain ⟨hsettled, hfr, htl⟩ := settleTable_tables h
      refine ⟨⟨t, ht, hset, ruleG_live ht h0⟩, hsettled, ?_, ?_⟩
      · intro j hj
        rw [hfr j hj]; exact List.getElem?_set_ne (Ne.symm hj)
      · rw [htl]; simp

theorem uphold_rule {c c' : Court} {k : Nat} (h : Court.uphold c k = some c') :
    ∃ g1, ruleG c.game k = some g1 ∧ c'.game.tables = g1.tables := by
  unfold Court.uphold at h; split at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
    exact ⟨g1, h1, Court.credit_tables h2⟩
  · cases h

theorem expire_rule {c c' : Court} {now k : Nat} (h : Court.expire c now k = some c') :
    ∃ g1, ruleG c.game k = some g1 ∧ c'.game.tables = g1.tables := by
  unfold Court.expire at h; split at h
  · split at h
    · exact uphold_rule h
    · cases h
  · cases h

theorem refund_tables {c c' : Court} {k : Nat} (h : Court.refund c k = some c') :
    c'.game.tables = c.game.tables := by
  unfold Court.refund at h; split at h
  · split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
      exact (Court.credit_tables h2).trans (Court.credit_tables h1)
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Court.credit_tables hg
  · cases h

/-! ## One market's tick -/

/-- What one market's tick did, for the reply. `mark` is the mark the market was brought to. -/
structure Row where
  market : Nat
  /-- The engine accounts liquidated. -/
  liquidated : List Nat
  faded : Bool
  upheld : Bool
  mark : Nat
deriving Repr

/-- **One market's tick**, the court it leaves. Bring the market to `now` (`prepG`: sync, liquidate, sync).
Then an unchallenged claim whose window has passed stands: the market is ruled real. Otherwise, if the market
has faded it is settled, and the bonds of a claim still open on it go back. A market that fades in this tick
is not ruled real: `Court.expire` goes through `ruleG`, which refuses a market that is not live. -/
def tickTo (c : Court) (now k : Nat) : Court :=
  match Court.expire { c with game := (prepG c.game now k).1 } now k with
  | some c3 => c3
  | none =>
    match fadeG (prepG c.game now k).1 k with
    | none => { c with game := (prepG c.game now k).1 }
    | some g3 => (Court.refund { c with game := g3 } k).getD { c with game := g3 }

/-- One market's tick, with what it did for the reply. -/
def tickMarket (c : Court) (now k : Nat) : Court × Row :=
  let p := prepG c.game now k
  let upheld := (Court.expire { c with game := p.1 } now k).isSome
  (tickTo c now k,
    ⟨k, p.2, !upheld && (fadeG p.1 k).isSome, upheld, (p.1.tables[k]?.map (·.market.mark)).getD 0⟩)

theorem tickTo_upheld {c c3 : Court} {now k : Nat}
    (he : Court.expire { c with game := (prepG c.game now k).1 } now k = some c3) : tickTo c now k = c3 := by
  simp [tickTo, he]

theorem tickTo_quiet {c : Court} {now k : Nat}
    (he : Court.expire { c with game := (prepG c.game now k).1 } now k = none)
    (hf : fadeG (prepG c.game now k).1 k = none) : tickTo c now k = { c with game := (prepG c.game now k).1 } := by
  simp [tickTo, he, hf]

theorem tickTo_faded {c : Court} {now k : Nat} {g3 : Game}
    (he : Court.expire { c with game := (prepG c.game now k).1 } now k = none)
    (hf : fadeG (prepG c.game now k).1 k = some g3) :
    tickTo c now k = (Court.refund { c with game := g3 } k).getD { c with game := g3 } := by
  simp [tickTo, he, hf]

/-- Returning bonds does not touch the tables. -/
theorem refund_getD_tables (c : Court) (k : Nat) : ((Court.refund c k).getD c).game.tables = c.game.tables := by
  cases hr : Court.refund c k with
  | none => rfl
  | some c4 => exact refund_tables hr

theorem tickMarket_conserved {c : Court} (now k : Nat) (hc : Conserved c.game) :
    Conserved (tickMarket c now k).1.game := by
  have hp := prepG_conserved now k hc
  show Conserved (tickTo c now k).game
  cases he : Court.expire { c with game := (prepG c.game now k).1 } now k with
  | some c3 => rw [tickTo_upheld he]; exact Court.expire_conserved he hp
  | none =>
    cases hf : fadeG (prepG c.game now k).1 k with
    | none => rw [tickTo_quiet he hf]; exact hp
    | some g3 =>
      rw [tickTo_faded he hf]
      have h3 : Conserved (Court.game { c with game := g3 }) := fadeG_conserved hf hp
      cases hr : Court.refund { c with game := g3 } k with
      | none => exact h3
      | some c4 => exact Court.refund_conserved hr h3

theorem tickMarket_balanced {c : Court} (now k : Nat) (hb : Court.Balanced c) :
    Court.Balanced (tickMarket c now k).1 := by
  show Court.Balanced (tickTo c now k)
  cases he : Court.expire { c with game := (prepG c.game now k).1 } now k with
  | some c3 => rw [tickTo_upheld he]; exact Court.expire_balanced he hb
  | none =>
    cases hf : fadeG (prepG c.game now k).1 k with
    | none => rw [tickTo_quiet he hf]; exact hb
    | some g3 =>
      rw [tickTo_faded he hf]
      have hb3 : Court.Balanced { c with game := g3 } := hb
      cases hr : Court.refund { c with game := g3 } k with
      | none => exact hb3
      | some c4 => exact Court.refund_balanced hr hb3

/-- **After one market's tick, if that market is still live its price is above 0.5.** -/
theorem tickMarket_live {c : Court} {now k : Nat} {t' : Table}
    (ht : (tickMarket c now k).1.game.tables[k]? = some t') (hl : Live t') :
    Rumor.fadedAt < priceNow t' now := by
  have ht0 : (tickTo c now k).game.tables[k]? = some t' := ht
  cases he : Court.expire { c with game := (prepG c.game now k).1 } now k with
  | some c3 =>
    rw [tickTo_upheld he] at ht0
    obtain ⟨g1, hr, htab⟩ := expire_rule he
    obtain ⟨_, ⟨ts, hts, hsettled⟩, _, _⟩ := ruleG_tables hr
    rw [htab, hts] at ht0; cases ht0
    have := hl.1; rw [hsettled] at this; cases this
  | none =>
    cases hf : fadeG (prepG c.game now k).1 k with
    | none => rw [tickTo_quiet he hf] at ht0; exact prepG_live ht0 hl
    | some g3 =>
      rw [tickTo_faded he hf, refund_getD_tables] at ht0
      obtain ⟨⟨ts, hts, hsettled⟩, _, _⟩ := fadeG_tables hf
      have ht1 : g3.tables[k]? = some t' := ht0
      rw [hts] at ht1; cases ht1
      have := hl.1; rw [hsettled] at this; cases this

/-- One market's tick leaves every other table as it was, and no table appears or disappears. -/
theorem tickMarket_frame (c : Court) (now k : Nat) :
    (∀ m, m ≠ k → (tickMarket c now k).1.game.tables[m]? = c.game.tables[m]?)
      ∧ (tickMarket c now k).1.game.tables.length = c.game.tables.length := by
  obtain ⟨pfr, ptl⟩ := prepG_frame c.game now k
  show (∀ m, m ≠ k → (tickTo c now k).game.tables[m]? = _) ∧ (tickTo c now k).game.tables.length = _
  cases he : Court.expire { c with game := (prepG c.game now k).1 } now k with
  | some c3 =>
    rw [tickTo_upheld he]
    obtain ⟨g1, hr, htab⟩ := expire_rule he
    obtain ⟨_, _, hfr, htl⟩ := ruleG_tables hr
    rw [htab]
    exact ⟨fun m hm => (hfr m hm).trans (pfr m hm), htl.trans ptl⟩
  | none =>
    cases hf : fadeG (prepG c.game now k).1 k with
    | none => rw [tickTo_quiet he hf]; exact ⟨pfr, ptl⟩
    | some g3 =>
      rw [tickTo_faded he hf, refund_getD_tables]
      obtain ⟨_, hfr, htl⟩ := fadeG_tables hf
      exact ⟨fun m hm => (hfr m hm).trans (pfr m hm), htl.trans ptl⟩

/-- **A claim that stands in a tick is a ruling on the market as `prepG` leaves it**: live, with every long
holding its maintenance margin. A long that did not was liquidated first, and is not paid at 100. -/
theorem tickMarket_upheld_margined {c : Court} {now k : Nat} (h : (tickMarket c now k).2.upheld = true) :
    ∃ t2 g3, (prepG c.game now k).1.tables[k]? = some t2 ∧ Live t2 ∧ (∀ i, i ≠ 0 → Margined t2 now i)
      ∧ ruleG (prepG c.game now k).1 k = some g3 := by
  have h' : (Court.expire { c with game := (prepG c.game now k).1 } now k).isSome = true := h
  obtain ⟨c3, he⟩ := Option.isSome_iff_exists.mp h'
  obtain ⟨g1, hr, _⟩ := expire_rule he
  obtain ⟨⟨t2, ht2, hl⟩, _, _, _⟩ := ruleG_tables hr
  exact ⟨t2, g1, ht2, hl, prepG_margined ht2 hl, hr⟩

/-! ## The whole tick -/

/-- Tick the markets in `ks`, in order. A market that is settled, or does not exist, is passed over. -/
def tickList (now : Nat) : Court → List Nat → Court × List Row
  | c, [] => (c, [])
  | c, k :: ks =>
    match c.game.tables[k]? with
    | some t =>
      if t.settled then tickList now c ks
      else ((tickList now (tickMarket c now k).1 ks).1, (tickMarket c now k).2 :: (tickList now (tickMarket c now k).1 ks).2)
    | none => tickList now c ks

/-- **The tick**: every unsettled market, in order. -/
def tickAll (c : Court) (now : Nat) : Court × List Row := tickList now c (List.range c.game.tables.length)

/-- Where one step of `tickList` leaves the court: unchanged, or after `tickMarket`. -/
def tickStep (c : Court) (now k : Nat) : Court :=
  match c.game.tables[k]? with
  | some t => if t.settled then c else (tickMarket c now k).1
  | none => c

theorem tickList_cons (now : Nat) (c : Court) (k : Nat) (ks : List Nat) :
    (tickList now c (k :: ks)).1 = (tickList now (tickStep c now k) ks).1 := by
  unfold tickStep
  cases h : c.game.tables[k]? with
  | none => simp [tickList, h]
  | some t =>
    cases hs : t.settled with
    | true => simp [tickList, h, hs]
    | false => simp [tickList, h, hs]

theorem tickStep_conserved {c : Court} (now k : Nat) (hc : Conserved c.game) :
    Conserved (tickStep c now k).game := by
  unfold tickStep; split
  · split
    · exact hc
    · exact tickMarket_conserved now k hc
  · exact hc

theorem tickStep_balanced {c : Court} (now k : Nat) (hb : Court.Balanced c) :
    Court.Balanced (tickStep c now k) := by
  unfold tickStep; split
  · split
    · exact hb
    · exact tickMarket_balanced now k hb
  · exact hb

theorem tickStep_frame (c : Court) (now k : Nat) :
    (∀ m, m ≠ k → (tickStep c now k).game.tables[m]? = c.game.tables[m]?)
      ∧ (tickStep c now k).game.tables.length = c.game.tables.length := by
  unfold tickStep; split
  · split
    · exact ⟨fun _ _ => rfl, rfl⟩
    · exact tickMarket_frame c now k
  · exact ⟨fun _ _ => rfl, rfl⟩

/-- After one step at market `k`, if that market is live its price is above 0.5. -/
theorem tickStep_live {c : Court} {now k : Nat} {t' : Table} (ht : (tickStep c now k).game.tables[k]? = some t')
    (hl : Live t') : Rumor.fadedAt < priceNow t' now := by
  unfold tickStep at ht
  cases h : c.game.tables[k]? with
  | none => rw [h] at ht; simp only at ht; rw [h] at ht; cases ht
  | some t =>
    rw [h] at ht; simp only at ht
    cases hs : t.settled with
    | true =>
      rw [hs] at ht; simp only [ite_true] at ht
      rw [h] at ht; cases ht
      have := hl.1; rw [hs] at this; cases this
    | false =>
      rw [hs] at ht
      exact tickMarket_live ht hl

theorem tickList_conserved (now : Nat) : ∀ (ks : List Nat) (c : Court), Conserved c.game →
    Conserved (tickList now c ks).1.game
  | [], _, hc => hc
  | k :: ks, c, hc => by
    rw [tickList_cons]; exact tickList_conserved now ks _ (tickStep_conserved now k hc)

theorem tickList_balanced (now : Nat) : ∀ (ks : List Nat) (c : Court), Court.Balanced c →
    Court.Balanced (tickList now c ks).1
  | [], _, hb => hb
  | k :: ks, c, hb => by
    rw [tickList_cons]; exact tickList_balanced now ks _ (tickStep_balanced now k hb)

theorem tickList_spec (now : Nat) : ∀ (ks : List Nat) (c : Court),
    (tickList now c ks).1.game.tables.length = c.game.tables.length
      ∧ (∀ m, m ∉ ks → (tickList now c ks).1.game.tables[m]? = c.game.tables[m]?)
      ∧ (∀ k ∈ ks, ∀ t', (tickList now c ks).1.game.tables[k]? = some t' → Live t' →
          Rumor.fadedAt < priceNow t' now)
  | [], _ => ⟨rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | k :: ks, c => by
    obtain ⟨hlen, hfr, hlive⟩ := tickList_spec now ks (tickStep c now k)
    obtain ⟨sfr, slen⟩ := tickStep_frame c now k
    rw [tickList_cons]
    refine ⟨hlen.trans slen, ?_, ?_⟩
    · intro m hm
      have hmk : m ≠ k := fun e => hm (by rw [e]; exact List.mem_cons_self)
      have hmks : m ∉ ks := fun e => hm (List.mem_cons_of_mem _ e)
      exact (hfr m hmks).trans (sfr m hmk)
    · intro j hj t' ht' hl
      by_cases hin : j ∈ ks
      · exact hlive j hin t' ht' hl
      · have hjk : j = k := by
          rcases List.mem_cons.mp hj with e | e
          · exact e
          · exact absurd e hin
        rw [hfr j hin, hjk] at ht'
        exact tickStep_live ht' hl

theorem tickAll_conserved {c : Court} (now : Nat) (hc : Conserved c.game) : Conserved (tickAll c now).1.game :=
  tickList_conserved now _ c hc

theorem tickAll_balanced {c : Court} (now : Nat) (hb : Court.Balanced c) : Court.Balanced (tickAll c now).1 :=
  tickList_balanced now _ c hb

/-- **After a tick, no live market has its price at or under 0.5.** Every market that is still live when the
tick is done has its price above 0.5 at that moment: a market whose price a liquidation took there has faded
and been settled in the same tick. -/
theorem tick_live_above_half {c : Court} {now k : Nat} {t' : Table}
    (ht : (tickAll c now).1.game.tables[k]? = some t') (hl : Live t') : Rumor.fadedAt < priceNow t' now := by
  obtain ⟨hlen, _, hlive⟩ := tickList_spec now (List.range c.game.tables.length) c
  have hk : k < (tickAll c now).1.game.tables.length := by
    rcases Nat.lt_or_ge k (tickAll c now).1.game.tables.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at ht; cases ht
  have hk' : k < c.game.tables.length := by
    have : (tickAll c now).1.game.tables.length = c.game.tables.length := hlen
    omega
  exact hlive k (List.mem_range.mpr hk') t' ht hl

/-! ## A ruling at `now` -/

/-- **The moderator rules a post real at `now`.** The market is first brought to `now` (`prepG`): longs under
maintenance margin are liquidated before anything is paid at 100. Then the ruling: if a claim is open on the
market it stands (`Court.uphold`), otherwise the game's `ruleG`. If `prepG` has faded the market the ruling is
refused, like any ruling on a market that has ended. Returns the accounts liquidated on the way. -/
def ruleAt (c : Court) (now k : Nat) : Option (Court × List Nat) :=
  let p := prepG c.game now k
  (if (c.claims[k]?.bind id).isSome then Court.uphold { c with game := p.1 } k
    else Court.lift { c with game := p.1 } (ruleG · k)).map (fun c' => (c', p.2))

theorem ruleAt_conserved {c : Court} {now k : Nat} {r : Court × List Nat} (h : ruleAt c now k = some r)
    (hc : Conserved c.game) : Conserved r.1.game := by
  have hp := prepG_conserved now k hc
  unfold ruleAt at h; simp only at h
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
  split at hc'
  · exact Court.uphold_conserved hc' hp
  · exact Court.lift_conserved hc' (fun _ _ hr hg => ruleG_conserved hr hg) hp

theorem ruleAt_balanced {c : Court} {now k : Nat} {r : Court × List Nat} (h : ruleAt c now k = some r)
    (hb : Court.Balanced c) : Court.Balanced r.1 := by
  unfold ruleAt at h; simp only at h
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
  split at hc'
  · exact Court.uphold_balanced hc' hb
  · exact Court.lift_balanced hc' hb

/-- **A ruling at `now` pays no long that was under its maintenance margin at `now`.** When `ruleAt` goes
through, the ruling is the game's `ruleG` applied to the market as `prepG` leaves it, and there the market is
live and every long holds its maintenance margin. A long that did not when the market was brought to `now`
was liquidated by the sweep (`sweepG_flat`): it has no position when everything settles at 100. -/
theorem ruleAt_margined {c : Court} {now k : Nat} {r : Court × List Nat} (h : ruleAt c now k = some r) :
    ∃ t2 g3, (prepG c.game now k).1.tables[k]? = some t2 ∧ Live t2 ∧ (∀ i, i ≠ 0 → Margined t2 now i)
      ∧ ruleG (prepG c.game now k).1 k = some g3 := by
  unfold ruleAt at h; simp only at h
  obtain ⟨c', hc', _⟩ := Option.map_eq_some_iff.mp h
  have hr : ∃ g3, ruleG (prepG c.game now k).1 k = some g3 := by
    split at hc'
    · obtain ⟨g1, h1, _⟩ := uphold_rule hc'; exact ⟨g1, h1⟩
    · obtain ⟨g1, h1, _⟩ := Option.map_eq_some_iff.mp hc'; exact ⟨g1, h1⟩
  obtain ⟨g3, hr⟩ := hr
  obtain ⟨⟨t2, ht2, hl⟩, _, _, _⟩ := ruleG_tables hr
  exact ⟨t2, g3, ht2, hl, prepG_margined ht2 hl, hr⟩

end Soon.Tick
