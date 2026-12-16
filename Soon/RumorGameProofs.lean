import Soon.RumorGame
import Soon.RumorProofs

/-!
# S👀N as a perp: the line's theorems, tied to the game

`Soon/RumorProofs.lean` proves things about `Rumor.pay` and a list of trades. `Soon/RumorGame.lean` is the
game the server runs. This file joins them: it proves that what the game charges for a trade, and for a
liquidation, is `Rumor.pay` and nothing else.

Issue #68 (L10). The definitions are in `Soon/RumorGame.lean` and are not changed here.
-/

namespace Soon.RumorGame

open Soon
open Soon.Table (closeAt closeAt_inv playersNet)

/-! ## Part 1: what a trade charges -/

/-- What a trade of `size` adds to the taker's realized PnL at mark `o`: what the new units are worth at the
mark, less everything that was paid. -/
def tradePnl (o : Nat) (size paid : Int) : Int := ((o : Int) * size).tdiv scale - paid

/-- **A moved account is worth what it was, plus the trade's PnL.** At the mark it was settled to, nothing
else enters: not the size of the position, not where it was entered. -/
theorem moved_equity (o : Nat) (a : Account) (dpos dpnl : Int) :
    equityAt o (moved o a dpos dpnl) = equityAt o a + dpnl := by
  simp [moved, equityAt, settle, markPnl_self]; omega

/-- Everything `tradeCost` does, when it succeeds: the taker and the LP are different accounts, each is
settled to the mark and moved by the size and by `tradePnl`, with opposite signs, and no other account
changes. -/
theorem tradeCost_some {e e' : Engine} {u lp : Nat} {size paid : Int} {o : Nat}
    (h : tradeCost e u lp size paid o = some e') :
    ∃ au al, e.accounts[u]? = some au ∧ e.accounts[lp]? = some al ∧ u ≠ lp
      ∧ e'.accounts[u]? = some (moved o au size (tradePnl o size paid))
      ∧ e'.accounts[lp]? = some (moved o al (-size) (-(tradePnl o size paid)))
      ∧ ∀ j, j ≠ u → j ≠ lp → e'.accounts[j]? = e.accounts[j]? := by
  unfold tradeCost at h; split at h
  · rename_i au al hu hl; simp only at h; split at h
    · rename_i hne; cases h
      have hul : u < e.accounts.length := by
        rcases Nat.lt_or_ge u e.accounts.length with hl' | hl'
        · exact hl'
        · rw [List.getElem?_eq_none hl'] at hu; cases hu
      have hll : lp < e.accounts.length := by
        rcases Nat.lt_or_ge lp e.accounts.length with hl' | hl'
        · exact hl'
        · rw [List.getElem?_eq_none hl'] at hl; cases hl
      refine ⟨au, al, hu, hl, hne, ?_, ?_, ?_⟩
      · show ((e.accounts.set u _).set lp _)[u]? = _
        rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hul]; rfl
      · show ((e.accounts.set u _).set lp _)[lp]? = _
        rw [List.getElem?_set_self (by rw [List.length_set]; exact hll)]; rfl
      · intro j hju hjl
        show ((e.accounts.set u _).set lp _)[j]? = _
        rw [List.getElem?_set_ne (Ne.symm hjl), List.getElem?_set_ne (Ne.symm hju)]
    · cases h
  · cases h

/-- Everything `tradeG` checks and does, when it succeeds. -/
theorem tradeG_some {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t i a0 e a, g.tables[k]? = some t ∧ seatOf t p = some i ∧ t.engine.accounts[i]? = some a0
      ∧ Live t ∧ Rumor.allowed t.market.curve (net t + size)
      ∧ tradeCost t.engine i 0 size (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size)
          t.market.mark = some e
      ∧ e.accounts[i]? = some a
      ∧ (Reduces a0.pos a.pos ∨ okSeat (min t.market.mark (Rumor.priceAt t.market now (net t + size)))
            (exitGap t.market.curve (now - t.market.openedAt) a.pos) a = true)
      ∧ g' = { g with tables := g.tables.set k { t with engine := e } } := by
  unfold tradeG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i i hi; split at h
      · cases h
      · rename_i a0 ha0; simp only at h; split at h
        · rename_i hcond; split at h
          · cases h
          · rename_i e he; split at h
            · cases h
            · rename_i a ha; split at h
              · rename_i hok; cases h
                exact ⟨t, i, a0, e, a, ht, hi, ha0, hcond.1, hcond.2.1, he, ha, hok, rfl⟩
              · cases h
        · cases h

/-- The table at `k` after it was replaced. -/
theorem tables_set_self {g : Game} {k : Nat} {t : Table} (ht : g.tables[k]? = some t) (t' : Table) :
    (g.tables.set k t')[k]? = some t' := by
  have hk : k < g.tables.length := by
    rcases Nat.lt_or_ge k g.tables.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at ht; cases ht
  exact List.getElem?_set_self hk

/-- **What a trade costs is `Rumor.pay` and nothing else.** When `tradeG` succeeds, the table's market does
not change, and in its engine:

- the seat is the old seat settled to the mark, with its position moved by `size` and its realized PnL moved
  by exactly `mark × size − Rumor.pay curve (now − openedAt) net size`;
- the house (account 0) is the old house settled to the mark, moved by the opposite of both;
- no other account changes.

So at the mark the seat is worth what it was, plus the mark value of the new units, less `Rumor.pay`. -/
theorem tradeG_charges {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t t' i au al, g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ seatOf t p = some i ∧ i ≠ 0
      ∧ t'.market = t.market
      ∧ t.engine.accounts[i]? = some au ∧ t.engine.accounts[0]? = some al
      ∧ t'.engine.accounts[i]? = some (moved t.market.mark au size
          (tradePnl t.market.mark size (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size)))
      ∧ t'.engine.accounts[0]? = some (moved t.market.mark al (-size)
          (-(tradePnl t.market.mark size (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size))))
      ∧ ∀ j, j ≠ i → j ≠ 0 → t'.engine.accounts[j]? = t.engine.accounts[j]? := by
  obtain ⟨t, i, a0, e, a, ht, hi, _, _, _, he, _, _, rfl⟩ := tradeG_some h
  obtain ⟨au, al, hu, hl, hne, hu', hl', hrest⟩ := tradeCost_some he
  exact ⟨t, { t with engine := e }, i, au, al, ht, tables_set_self ht _, hi, hne, rfl, hu, hl, hu', hl', hrest⟩

/-- The same, as one number: at the mark, the seat's equity after the trade is its equity before, plus what
the new units are worth at the mark, less `Rumor.pay`; and the house's moves by the opposite. -/
theorem tradeG_equity {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t t' i au al au' al', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ seatOf t p = some i
      ∧ t.engine.accounts[i]? = some au ∧ t.engine.accounts[0]? = some al
      ∧ t'.engine.accounts[i]? = some au' ∧ t'.engine.accounts[0]? = some al'
      ∧ equityAt t.market.mark au' = equityAt t.market.mark au + ((t.market.mark : Int) * size).tdiv scale
          - Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size
      ∧ equityAt t.market.mark al' = equityAt t.market.mark al - ((t.market.mark : Int) * size).tdiv scale
          + Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size := by
  obtain ⟨t, t', i, au, al, ht, ht', hi, _, _, hu, hl, hu', hl', _⟩ := tradeG_charges h
  refine ⟨t, t', i, au, al, _, _, ht, ht', hi, hu, hl, hu', hl', ?_, ?_⟩
  · rw [moved_equity]; unfold tradePnl; omega
  · rw [moved_equity]; unfold tradePnl; omega

/-- **A trade moves the players' net position by exactly its size.** -/
theorem tradeG_net {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ net t' = net t + size := by
  obtain ⟨t, i, a0, e, a, ht, _, _, _, _, he, _, _, rfl⟩ := tradeG_some h
  obtain ⟨au, al, hu, hl, hne, hu', hl', _⟩ := tradeCost_some he
  refine ⟨t, _, ht, tables_set_self ht _, ?_⟩
  simp only [net, playersNet, hl, hl', Option.map_some, Option.getD_some, moved, settle]
  omega

/-- **A trade keeps the table's balance sheet exact at the mark.** -/
theorem tradeG_inv {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t'.market = t.market
      ∧ (Inv t.market.mark t.engine → Inv t'.market.mark t'.engine) := by
  obtain ⟨t, i, a0, e, a, ht, _, _, _, _, he, _, _, rfl⟩ := tradeG_some h
  exact ⟨t, { t with engine := e }, ht, tables_set_self ht _, rfl, fun hi => tradeCost_inv he hi⟩

/-- A trade that goes through leaves the players' net position on the line. -/
theorem tradeG_allowed {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ Rumor.allowed t'.market.curve (net t') := by
  obtain ⟨t, t', ht, ht', hn⟩ := tradeG_net h
  obtain ⟨t2, i, a0, e, a, ht2, _, _, _, hal, _, _, _, hg⟩ := tradeG_some h
  rw [ht] at ht2; cases ht2
  subst hg
  rw [tables_set_self ht] at ht'; cases ht'
  exact ⟨t, _, ht, tables_set_self ht _, by rw [hn]; exact hal⟩

/-! ### Liquidation is one more trade on the line -/

/-- Everything `liquidateG` checks and does, when it succeeds. -/
theorem liquidateG_some {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g') :
    ∃ t a e1 e2, g.tables[k]? = some t ∧ t.engine.accounts[i]? = some a
      ∧ Live t ∧ i ≠ 0 ∧ 0 < a.pos
      ∧ longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
          (settle t.market.mark a) = false
      ∧ tradeCost t.engine i 0 (-a.pos)
          (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos)) t.market.mark = some e1
      ∧ closeAt e1 i t.market.mark = some e2
      ∧ g' = { g with tables := g.tables.set k { t with engine := e2 } } := by
  unfold liquidateG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i a ha; simp only at h; split at h
      · rename_i hcond
        obtain ⟨e2, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
        exact ⟨t, a, e1, e2, ht, ha, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h1, h2, rfl⟩
      · cases h

/-- `closeAt` changes only the account it closes. -/
theorem closeAt_other {e e' : Engine} {i o : Nat} (h : closeAt e i o = some e') {j : Nat} (hj : j ≠ i) :
    e'.accounts[j]? = e.accounts[j]? := by
  unfold closeAt at h; split at h
  · cases h
  · simp only at h; split at h
    · cases h; exact List.getElem?_set_ne (Ne.symm hj)
    · cases h; exact List.getElem?_set_ne (Ne.symm hj)

/-- **A liquidation is one more trade on the line.** When `liquidateG` succeeds on a seat holding `a`, there
is a state in between, `e1`, which is exactly the seat selling its whole position to the house through
`tradeCost`, for `Rumor.pay curve (now − openedAt) net (−a.pos)`: the same charge, at the same place on the
line, as if the player had sold it. In `e1` the seat is flat and worth, at the mark, what it was worth less
the mark value of the position and less `Rumor.pay` (a sale: `pay` is negative, so this adds the proceeds
less the fee). The house in the final state is the old house settled to the mark, with the position and the
opposite PnL: closing the seat afterwards takes nothing more from the house and gives it nothing more. -/
theorem liquidateG_charges {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g') :
    ∃ t t' a al e1, g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t'.market = t.market
      ∧ t.engine.accounts[i]? = some a ∧ t.engine.accounts[0]? = some al ∧ i ≠ 0 ∧ 0 < a.pos
      ∧ tradeCost t.engine i 0 (-a.pos)
          (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos)) t.market.mark = some e1
      ∧ closeAt e1 i t.market.mark = some t'.engine
      ∧ e1.accounts[i]? = some (moved t.market.mark a (-a.pos)
          (tradePnl t.market.mark (-a.pos)
            (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos))))
      ∧ t'.engine.accounts[0]? = some (moved t.market.mark al (- -a.pos)
          (-(tradePnl t.market.mark (-a.pos)
            (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos))))) := by
  obtain ⟨t, a, e1, e2, ht, ha, _, hi0, hpos, _, h1, h2, rfl⟩ := liquidateG_some h
  obtain ⟨au, al, hu, hl, _, hu', hl', _⟩ := tradeCost_some h1
  rw [ha] at hu; cases hu
  refine ⟨t, { t with engine := e2 }, a, al, e1, ht, tables_set_self ht _, rfl, ha, hl, hi0, hpos, h1, h2,
    hu', ?_⟩
  show e2.accounts[0]? = _
  rw [closeAt_other h2 (Ne.symm hi0)]; exact hl'

/-- What the liquidated seat is worth after the sale and before it is closed: its equity at the mark, less
the mark value of its position, less `Rumor.pay` for selling all of it. Nothing else is charged. -/
theorem liquidateG_equity {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g') :
    ∃ t a e1 a1, g.tables[k]? = some t ∧ t.engine.accounts[i]? = some a
      ∧ tradeCost t.engine i 0 (-a.pos)
          (Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos)) t.market.mark = some e1
      ∧ e1.accounts[i]? = some a1 ∧ a1.pos = 0
      ∧ equityAt t.market.mark a1 = equityAt t.market.mark a + ((t.market.mark : Int) * (-a.pos)).tdiv scale
          - Rumor.pay t.market.curve (now - t.market.openedAt) (net t) (-a.pos) := by
  obtain ⟨t, t', a, al, e1, ht, _, _, ha, _, _, _, h1, _, hs, _⟩ := liquidateG_charges h
  refine ⟨t, a, e1, _, ht, ha, h1, hs, ?_, ?_⟩
  · simp only [moved, settle]; omega
  · rw [moved_equity]; unfold tradePnl; omega

/-- **After a liquidation the seat is flat and the players' net position has fallen by the seat's size.** -/
theorem liquidateG_net {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g') :
    ∃ t t' a a', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t.engine.accounts[i]? = some a
      ∧ t'.engine.accounts[i]? = some a' ∧ a'.pos = 0 ∧ net t' = net t - a.pos := by
  obtain ⟨t, a, e1, e2, ht, ha, _, hi0, _, _, h1, h2, rfl⟩ := liquidateG_some h
  obtain ⟨au, al, hu, hl, _, _, hl', _⟩ := tradeCost_some h1
  obtain ⟨a', ha', hp, _, _⟩ := Table.closeAt_flat h2
  have hl2 := hl'
  rw [← closeAt_other h2 (Ne.symm hi0)] at hl2
  refine ⟨t, _, a, a', ht, tables_set_self ht _, ha, ha', hp, ?_⟩
  simp only [net, playersNet, hl, hl2, Option.map_some, Option.getD_some, moved, settle]
  omega

/-- **A liquidation keeps the table's balance sheet exact at the mark.** -/
theorem liquidateG_inv {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t'.market = t.market
      ∧ (Inv t.market.mark t.engine → Inv t'.market.mark t'.engine) := by
  obtain ⟨t, t', a, al, e1, ht, ht', hm, _, _, _, _, h1, h2, _, _⟩ := liquidateG_charges h
  exact ⟨t, t', ht, ht', hm, fun hi => by rw [hm]; exact closeAt_inv h2 (tradeCost_inv h1 hi)⟩

/-! ## Part 2: a live table is not free to trade -/

/-- **After a sync, a table that is still live has a price above 0.5 and a bleed above zero.** The bleed is
exactly zero after twenty half-lives, and there a trade is free; `syncG` fades the market long before. -/
theorem syncG_live {g g' : Game} {now k : Nat} {t' : Table} (h : syncG g now k = some g')
    (ht' : g'.tables[k]? = some t') (hl : t'.market.status = Rumor.Status.live) :
    Rumor.fadedAt < priceNow t' now
      ∧ 0 < Rumor.bleed t'.market.curve.half (now - t'.market.openedAt)
      ∧ 0 < Rumor.levelE t'.market.curve (net t') := by
  unfold syncG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
      rw [tables_set_self ht] at ht'; cases ht'
      have hc := Rumor.touch_curve t.market now (net t)
      have hn : net { t with market := Rumor.touch t.market now (net t) } = net t := rfl
      simp only [priceNow, Rumor.priceAt, hn, hc.1, hc.2]
      exact ⟨Rumor.touch_live_price hl, Rumor.touch_live_bleed hl, Rumor.touch_live_level hl⟩
    · cases h

/-- So every purchase at a live, just-synced table costs more than zero and carries a fee. -/
theorem syncG_live_buy_costs {g g' : Game} {now k : Nat} {t' : Table} {s : Int} (h : syncG g now k = some g')
    (ht' : g'.tables[k]? = some t') (hl : t'.market.status = Rumor.Status.live) (hs : 0 < s) :
    0 < Rumor.cost t'.market.curve (now - t'.market.openedAt) (net t') s
      ∧ 0 < Rumor.fee (Rumor.cost t'.market.curve (now - t'.market.openedAt) (net t') s) := by
  obtain ⟨_, hb, hlv⟩ := syncG_live h ht' hl
  have hc := Rumor.cost_pos hb hlv hs
  exact ⟨hc, Rumor.fee_pos (by omega)⟩

/-! ## Part 3: what a long that passes the margin rule can lose

`longOk o bps gap a` says: the seat's equity at index `o`, less its exit gap, covers `bps` of its notional at
`o`. Here is what that buys when the whole position is sold along the line at that moment.

The answer, in words. Write `lag` for how much more the index `o` values the position than the price does.

- `long_sale_equity`: after the sale the seat is worth at least its margin, less the fee, less the lag. The
  examples at the end reach this bound to the millionth.
- `long_sale_floor`: for any margin of 0.5% or more the margin covers the fee, so the seat owes at most the
  lag. **The fee does not need to be folded into the gap.**
- `long_sale_no_debt`: checked at an index at or below the price, there is no lag and the seat owes nothing.
  That is the check `tradeG` and `defund` make (the lower of the mark and the price).
- What is left is the lag alone. `liquidateG` checks at the mark, and the mark trails a falling price, so a
  seat that cannot be liquidated yet can already owe: the last example. -/

/-- What a long is worth once its whole position has been sold along the line, `t` seconds after the market
opened, with the players net long `n`, booked at index `o`: its equity at `o` plus the PnL of that sale. This
is the seat `liquidateG` leaves before closing it (`liquidateG_equity`), and what `tradeG` leaves for a
player who sells everything (`tradeG_equity`). -/
def afterSale (c : Rumor.Curve) (t : Nat) (n : Int) (o : Nat) (a : Account) : Int :=
  equityAt o a + tradePnl o (-a.pos) (Rumor.pay c t n (-a.pos))

/-- How much more the index `o` values a position than the price does: zero or less when `o` is at or below
the price, and the mark's lag when `o` is a mark that trails a falling price. -/
def markLag (c : Rumor.Curve) (t : Nat) (n : Int) (o : Nat) (pos : Int) : Int :=
  ((o : Int) * pos) / 1000000 - ((Rumor.price c t n : Int) * pos) / 1000000

private theorem proceeds_ge {X P q G : Int} (hq : 0 ≤ q) (hP : P * 1000000000000 ≤ X) :
    (P * q) / 1000000 - (G / 2000000000000000000 + 1) ≤ (2 * X * q - G) / 2000000000000000000 := by
  have h1 := Int.mul_le_mul_of_nonneg_right hP hq
  rw [Int.mul_right_comm] at h1
  rw [Int.mul_assoc 2 X q]
  generalize P * q = Q at h1 ⊢
  generalize X * q = Y at h1 ⊢
  omega

/-- The price, scaled back up, is at most the bleed times the level. -/
theorem price_le_exact {c : Rumor.Curve} (t : Nat) {n : Int} (hL : 0 ≤ Rumor.levelE c n) :
    (Rumor.price c t n : Int) * 1000000000000 ≤ (Rumor.bleed c.half t : Int) * Rumor.levelE c n := by
  have hX : 0 ≤ (Rumor.bleed c.half t : Int) * Rumor.levelE c n := Int.mul_nonneg (Int.natCast_nonneg _) hL
  unfold Rumor.price
  simp only [Rumor.unit]
  generalize (Rumor.bleed c.half t : Int) * Rumor.levelE c n = X at hX ⊢
  omega

/-- **A sale of `q` units fetches at least the price times `q`, less the exit gap.** This is what the exit
gap is for, with the rounding of the price, of the gap and of the cost all counted. -/
theorem sale_proceeds {c : Rumor.Curve} (t : Nat) {n : Int} (q : Nat) (hL : 0 ≤ Rumor.levelE c n) :
    ((Rumor.price c t n : Int) * q) / 1000000 - (exitGap c t q : Int) ≤ -(Rumor.cost c t n (-(q : Int))) := by
  have hA : Rumor.area2 c n (-(q : Int))
      = (c.slope : Int) * ((q : Int) * q) - 2 * Rumor.levelE c n * q := by
    have := exitGap_exact c n q; omega
  have hx : -((Rumor.bleed c.half t : Int) * Rumor.area2 c n (-(q : Int)))
      = 2 * ((Rumor.bleed c.half t : Int) * Rumor.levelE c n) * q
        - (Rumor.bleed c.half t : Int) * (c.slope : Int) * ((q : Int) * q) := by
    rw [hA]; grind
  have hD : 2 * Rumor.unit * Rumor.unit * Rumor.unit = 2000000000000000000 := by decide
  have hgap : ((exitGap c t (q : Int) : Nat) : Int)
      = ((Rumor.bleed c.half t : Int) * (c.slope : Int) * ((q : Int) * q)) / 2000000000000000000 + 1 := by
    unfold exitGap
    rw [hD, Int.natAbs_natCast]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_ediv]
    rfl
  unfold Rumor.cost Rumor.cdiv
  rw [Rumor.costDen_eq, Int.neg_neg, hx, hgap]
  exact proceeds_ge (Int.natCast_nonneg q) (price_le_exact t hL)

/-- A sale that stays on the line fetches at least zero. -/
theorem sale_proceeds_nonneg {c : Rumor.Curve} (t : Nat) {n : Int} (q : Nat) (hL : 0 ≤ Rumor.levelE c n)
    (hL' : 0 ≤ Rumor.levelE c (n - q)) : 0 ≤ -(Rumor.cost c t n (-(q : Int))) := by
  unfold Rumor.cost Rumor.cdiv
  rw [Rumor.costDen_eq, Int.neg_neg]
  apply Int.ediv_nonneg _ (by decide)
  rw [Rumor.area2_eq_ends, Int.mul_neg, Int.mul_neg, Int.neg_neg]
  rw [Int.sub_eq_add_neg] at hL'
  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by omega) (Int.natCast_nonneg q))

private theorem sold_at (o q : Nat) : ((o : Int) * -(q : Int)).tdiv scale = -(((o : Int) * q) / 1000000) := by
  unfold scale
  rw [Int.mul_neg, Int.neg_tdiv,
    Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg q))]

/-- **The bound.** A long that passes `longOk` at index `o` and is sold along the line at that moment is
worth, after the sale, at least its margin (`bps` of its notional at `o`), less the fee on the sale, less the
lag of `o` over the price. Nothing else can be lost: the exit gap pays for the slope, to the millionth. -/
theorem long_sale_equity {c : Rumor.Curve} {t : Nat} {n : Int} {o bps : Nat} {a : Account}
    (hp : 0 < a.pos) (hL : 0 ≤ Rumor.levelE c n) (hok : longOk o bps (exitGap c t a.pos) a = true) :
    a.pos * o * bps ≤ (afterSale c t n o a + Rumor.fee (Rumor.cost c t n (-a.pos)) + markLag c t n o a.pos)
      * 10000000000 := by
  obtain ⟨q, hq⟩ : ∃ q : Nat, a.pos = (q : Int) := ⟨a.pos.toNat, by omega⟩
  unfold longOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  unfold afterSale tradePnl Rumor.pay markLag
  rw [hq] at h1 ⊢
  have hA := sale_proceeds t q hL
  rw [sold_at]
  obtain ⟨En, hEn⟩ : ∃ En : Nat, equityAt o a = (En : Int) := ⟨_, (Int.toNat_of_nonneg h2).symm⟩
  rw [hEn] at h1 ⊢
  rw [Int.toNat_natCast, Int.natAbs_natCast] at h1
  generalize exitGap c t (q : Int) = gap at h1 hA
  generalize Rumor.cost c t n (-(q : Int)) = C at hA ⊢
  generalize Rumor.fee C = f
  have h1' : ((q * o * bps + gap * 10000 * 1000000 : Nat) : Int) ≤ ((En * 10000 * 1000000 : Nat) : Int) :=
    Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul] at h1'
  omega

/-- **The margin covers the fee.** With a margin of 0.5% or more (the game's are 16.67% and 33.34%), a long
that passes `longOk` at `o` and is sold along the line owes at most the lag of `o` over the price. The fee on
the sale is 0.5% of less than the notional, so it never has to be folded into the exit gap. -/
theorem long_sale_floor {c : Rumor.Curve} {t : Nat} {n : Int} {o bps : Nat} {a : Account}
    (hp : 0 < a.pos) (hL : 0 ≤ Rumor.levelE c n) (hL' : 0 ≤ Rumor.levelE c (n - a.pos)) (hb : 50 ≤ bps)
    (hok : longOk o bps (exitGap c t a.pos) a = true) :
    -(max 0 (markLag c t n o a.pos)) ≤ afterSale c t n o a := by
  obtain ⟨q, hq⟩ : ∃ q : Nat, a.pos = (q : Int) := ⟨a.pos.toNat, by omega⟩
  unfold longOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  unfold afterSale tradePnl Rumor.pay markLag
  rw [hq] at h1 hL' ⊢
  have hA := sale_proceeds t q hL
  have hN := sale_proceeds_nonneg t q hL hL'
  rw [sold_at]
  obtain ⟨En, hEn⟩ : ∃ En : Nat, equityAt o a = (En : Int) := ⟨_, (Int.toNat_of_nonneg h2).symm⟩
  rw [hEn] at h1 ⊢
  rw [Int.toNat_natCast, Int.natAbs_natCast] at h1
  generalize exitGap c t (q : Int) = gap at h1 hA
  generalize Rumor.cost c t n (-(q : Int)) = C at hA hN ⊢
  unfold Rumor.fee
  have h1' : ((q * o * bps + gap * 10000 * 1000000 : Nat) : Int) ≤ ((En * 10000 * 1000000 : Nat) : Int) :=
    Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul] at h1'
  have hW : 0 ≤ (o : Int) * q := Int.mul_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg q)
  have hm : (o : Int) * q * 50 ≤ (o : Int) * q * bps := Int.mul_le_mul_of_nonneg_left (by omega) hW
  rw [Int.mul_comm (q : Int) o] at h1'
  generalize (o : Int) * q = W at h1' hW hm ⊢
  generalize W * (bps : Int) = Z at h1' hm
  generalize ((Rumor.price c t n : Int) * q) / 1000000 = V at hA ⊢
  omega

/-- **Checked at or below the price, a long owes nothing.** `tradeG` and `defund` check the margin rule at
the lower of the mark and the price; a long that passes there and is sold along the line at once, at that
index, ends with at least zero, fee included. -/
theorem long_sale_no_debt {c : Rumor.Curve} {t : Nat} {n : Int} {o bps : Nat} {a : Account}
    (hp : 0 < a.pos) (hL : 0 ≤ Rumor.levelE c n) (hL' : 0 ≤ Rumor.levelE c (n - a.pos)) (hb : 50 ≤ bps)
    (ho : o ≤ Rumor.price c t n) (hok : longOk o bps (exitGap c t a.pos) a = true) :
    0 ≤ afterSale c t n o a := by
  have h := long_sale_floor hp hL hL' hb hok
  have hl : markLag c t n o a.pos ≤ 0 := by
    unfold markLag
    have := Int.ediv_le_ediv (c := 1000000) (by decide)
      (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ho) (Int.le_of_lt hp))
    omega
  omega

/-- The game books a sale at the mark, and the seat it checked was entered at the mark. Booking at the mark
instead of at a lower index `o` changes the result by at most one millionth, from rounding. -/
theorem afterSale_at_entry {c : Rumor.Curve} {t : Nat} {n : Int} {o : Nat} {a : Account} (hp : 0 < a.pos)
    (ho : o ≤ a.entry) : afterSale c t n o a - 1 ≤ afterSale c t n a.entry a := by
  obtain ⟨q, hq⟩ : ∃ q : Nat, a.pos = (q : Int) := ⟨a.pos.toNat, by omega⟩
  unfold afterSale tradePnl equityAt
  rw [markPnl_self, hq, sold_at, sold_at]
  unfold markPnl
  have hneg : ((o : Int) - (a.entry : Int)) * (q : Int) = -((((a.entry : Int) - o)) * q) := by
    rw [← Int.neg_mul]; congr 1; omega
  have hnn : 0 ≤ ((a.entry : Int) - o) * (q : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg q)
  rw [hneg, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg hnn, Int.sub_mul]
  unfold scale
  generalize (a.entry : Int) * q = M
  generalize (o : Int) * q = W
  omega

/-- **After a trade that passed the margin rule.** A long seat entered at the mark `a.entry` that passes
`longOk` at an index `o` at or below both the mark and the price, as `tradeG` requires, and is then sold
along the line at once, ends with at least minus one millionth: no debt beyond one unit of rounding. -/
theorem checked_long_no_debt {c : Rumor.Curve} {t : Nat} {n : Int} {o bps : Nat} {a : Account}
    (hp : 0 < a.pos) (hL : 0 ≤ Rumor.levelE c n) (hL' : 0 ≤ Rumor.levelE c (n - a.pos)) (hb : 50 ≤ bps)
    (hom : o ≤ a.entry) (ho : o ≤ Rumor.price c t n) (hok : longOk o bps (exitGap c t a.pos) a = true) :
    -1 ≤ afterSale c t n a.entry a := by
  have h1 := long_sale_no_debt hp hL hL' hb ho hok
  have h2 := afterSale_at_entry (c := c) (t := t) (n := n) hp hom
  omega

/-! ### The bound is reached

The example curve (opens at 15, 0.008 a unit), at the open, one seat long 100 units and nobody else: the
price is 15.8 and the seat's exit gap is 40.000001. Selling everything fetches 1540 and the fee is 7.7. -/

/-- No lag. The seat holds exactly the initial margin at the price (526.772) plus its gap, to the millionth:
one millionth less and `longOk` refuses. Sold at once it is left with the margin less the fee, 519.072: the
bound of `long_sale_equity`, plus the one millionth the gap rounds up. -/
example :
    longOk 15800000 initBps (exitGap Rumor.example15 0 100000000) ⟨566772001, 0, 100000000, 15800000⟩ = true
    ∧ longOk 15800000 initBps (exitGap Rumor.example15 0 100000000) ⟨566772000, 0, 100000000, 15800000⟩ = false
    ∧ afterSale Rumor.example15 0 100000000 15800000 ⟨566772001, 0, 100000000, 15800000⟩ = 519072001 := by
  decide +kernel

/-- **A lagging mark.** The same seat, but the mark is still at 19 while the price is 15.8 (others sold; the
mark moves one point a minute). The seat holds the maintenance margin at the mark (316.73) plus its gap, so
`liquidateG` refuses to liquidate it. Sold along the line it ends at −10.969999: it already owes. The lag is
320, the margin less the fee is 309.03, and the bound of `long_sale_equity` is reached to the millionth. -/
example :
    longOk 19000000 maintBps (exitGap Rumor.example15 0 100000000) ⟨356730001, 0, 100000000, 19000000⟩ = true
    ∧ afterSale Rumor.example15 0 100000000 19000000 ⟨356730001, 0, 100000000, 19000000⟩ = -10969999
    ∧ markLag Rumor.example15 0 100000000 19000000 100000000 = 320000000
    ∧ Rumor.fee (Rumor.cost Rumor.example15 0 100000000 (-100000000)) = 7700000
    ∧ (100000000 * 19000000 * maintBps : Int) = (-10969999 + 7700000 + 320000000 - 1) * 10000000000 := by
  decide +kernel

/-! ## Part 4: selling alone cannot close a market

Issue #133. A crowd of shorts could sell a market down to 0.5 in a minute, where `syncG` marks it faded. The
game now refuses a sale that leaves the players net short with the price under `Rumor.shortFloor`
(`Rumor.underFloor`). The theorem here says what that buys: at one moment, no sequence of trades takes a
market that is not fading to one that fades.

It is about one moment. Over time the bleed still lowers every price, and a market that the shorts hold at
the floor fades two half-lives later (from 2.0 to 0.5), sooner than it would with nobody short. That is not
ruled out here.

Issue #152: a liquidation also sells along the line. `liquidateFloorG` sells only the part of the position
the floor lets through and has the house take over the rest for nothing, so a liquidation cannot take the
price under the floor either. Liquidations are steps of the theorem below. -/

/-- A trade that goes through is not under the floor. -/
theorem tradeG_floor {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g') :
    ∃ t, g.tables[k]? = some t
      ∧ ¬ Rumor.underFloor t.market.curve (now - t.market.openedAt) (net t) size := by
  unfold tradeG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · split at h
      · cases h
      · simp only at h; split at h
        · rename_i hcond; exact ⟨t, ht, hcond.2.2⟩
        · cases h

/-- Table `k` is live and not fading at `now`: its price is above `fadedAt`, and so is its price at net zero
(the bled opening level, which no trade moves). -/
def AboveFade (g : Game) (now k : Nat) : Prop :=
  ∃ t, g.tables[k]? = some t ∧ Live t ∧ Rumor.fadedAt < Rumor.priceAt t.market now 0
    ∧ Rumor.fadedAt < priceNow t now

/-- A trade at a table that is not fading leaves it not fading. -/
theorem tradeG_above {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g')
    (ha : AboveFade g now k) : AboveFade g' now k := by
  obtain ⟨t, ht, hl, h0, h1⟩ := ha
  obtain ⟨t3, ht3, hf⟩ := tradeG_floor h
  rw [ht] at ht3; cases ht3
  obtain ⟨t4, t', ht4, ht', hn⟩ := tradeG_net h
  rw [ht] at ht4; cases ht4
  obtain ⟨t2, i, a0, e, a, ht2, _, _, _, _, _, _, _, hg⟩ := tradeG_some h
  rw [ht] at ht2; cases ht2
  subst hg
  rw [tables_set_self ht] at ht'; cases ht'
  refine ⟨_, tables_set_self ht _, hl, h0, ?_⟩
  show Rumor.fadedAt < Rumor.price t.market.curve (now - t.market.openedAt) (net { t with engine := e })
  rw [hn]
  exact Rumor.floor_keeps_above h0 h1 hf

/-- A sync at a table that is not fading leaves it live and not fading: only the mark moves. -/
theorem syncG_above {g g' : Game} {now k : Nat} (h : syncG g now k = some g') (ha : AboveFade g now k) :
    AboveFade g' now k := by
  obtain ⟨t, ht, hl, h0, h1⟩ := ha
  unfold syncG at h; rw [ht] at h; simp only [hl.1, ite_true] at h; cases h
  have hc := Rumor.touch_curve t.market now (net t)
  have hp : ¬ Rumor.priceAt t.market now (net t) ≤ Rumor.fadedAt := by unfold priceNow at h1; omega
  have hs : (Rumor.touch t.market now (net t)).status = Rumor.Status.live := by
    simp [Rumor.touch, hl.2, hp]
  refine ⟨_, tables_set_self ht _, ⟨rfl, hs⟩, ?_, ?_⟩
  · simp only [Rumor.priceAt, hc.1, hc.2]; exact h0
  · show Rumor.fadedAt < Rumor.priceAt (Rumor.touch t.market now (net t)) now (net t)
    simp only [Rumor.priceAt, hc.1, hc.2]; exact h1

/-! ### A liquidation with the floor -/

/-- Everything `liquidateFloorG` checks and does, when it succeeds. -/
theorem liquidateFloorG_some {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g') :
    ∃ t a e1 e2, g.tables[k]? = some t ∧ t.engine.accounts[i]? = some a
      ∧ Live t ∧ i ≠ 0 ∧ 0 < a.pos
      ∧ longOk t.market.mark maintBps (exitGap t.market.curve (now - t.market.openedAt) a.pos)
          (settle t.market.mark a) = false
      ∧ tradeCost t.engine i 0 (-a.pos)
          (Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
            (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos))) t.market.mark = some e1
      ∧ closeAt e1 i t.market.mark = some e2
      ∧ g' = { g with tables := g.tables.set k { t with
          engine := e2
          floored := t.floored
            + (a.pos - Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos) } } := by
  unfold liquidateFloorG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i a ha; simp only at h; split at h
      · rename_i hcond
        obtain ⟨e2, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
        exact ⟨t, a, e1, e2, ht, ha, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h1, h2, rfl⟩
      · cases h

/-- **What a liquidation with the floor charges, and who pays.** The seat's whole position goes to the house
at the mark. The seat is paid `Rumor.pay` for a sale of `Rumor.sellable` units from where the players stand,
exactly what a player selling that many units would get, and nothing for the rest of its position. So after
the sale and before it is closed the seat is flat and worth, at the mark, what it was worth, less the mark
value of the whole position, less that `Rumor.pay` (negative for a sale: this adds the proceeds less the
fee). The house is worth the opposite more: **the units it takes over without selling cost it nothing.** -/
theorem liquidateFloorG_equity {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g') :
    ∃ t a al e1 a1 al1, g.tables[k]? = some t ∧ t.engine.accounts[i]? = some a
      ∧ t.engine.accounts[0]? = some al
      ∧ tradeCost t.engine i 0 (-a.pos)
          (Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
            (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos))) t.market.mark = some e1
      ∧ e1.accounts[i]? = some a1 ∧ a1.pos = 0 ∧ e1.accounts[0]? = some al1
      ∧ equityAt t.market.mark a1 = equityAt t.market.mark a + ((t.market.mark : Int) * (-a.pos)).tdiv scale
          - Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
              (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos))
      ∧ equityAt t.market.mark al1 = equityAt t.market.mark al - ((t.market.mark : Int) * (-a.pos)).tdiv scale
          + Rumor.pay t.market.curve (now - t.market.openedAt) (net t)
              (-(Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos)) := by
  obtain ⟨t, a, e1, e2, ht, ha, _, _, _, _, h1, _, _⟩ := liquidateFloorG_some h
  obtain ⟨au, al, hu, hl, _, hu', hl', _⟩ := tradeCost_some h1
  rw [ha] at hu; cases hu
  refine ⟨t, a, al, e1, _, _, ht, ha, hl, h1, hu', ?_, hl', ?_, ?_⟩
  · simp only [moved, settle]; omega
  · rw [moved_equity]; unfold tradePnl; omega
  · rw [moved_equity]; unfold tradePnl; omega

/-- **After a liquidation with the floor the seat is flat, and the net position the price is read from has
fallen by the part that was sold and no further.** The market itself (line, mark, status) is unchanged. -/
theorem liquidateFloorG_net {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g') :
    ∃ t t' a a', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t.engine.accounts[i]? = some a
      ∧ t'.engine.accounts[i]? = some a' ∧ a'.pos = 0 ∧ t'.market = t.market ∧ t'.settled = t.settled
      ∧ net t' = net t - Rumor.sellable t.market.curve (now - t.market.openedAt) (net t) a.pos := by
  obtain ⟨t, a, e1, e2, ht, ha, _, hi0, _, _, h1, h2, rfl⟩ := liquidateFloorG_some h
  obtain ⟨au, al, hu, hl, _, _, hl', _⟩ := tradeCost_some h1
  obtain ⟨a', ha', hp, _, _⟩ := Table.closeAt_flat h2
  have hl2 := hl'
  rw [← closeAt_other h2 (Ne.symm hi0)] at hl2
  refine ⟨t, _, a, a', ht, tables_set_self ht _, ha, ha', hp, rfl, rfl, ?_⟩
  simp only [net, playersNet, hl, hl2, Option.map_some, Option.getD_some, moved, settle]
  omega

/-- **A liquidation with the floor keeps the table's balance sheet exact at the mark.** -/
theorem liquidateFloorG_inv {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g') :
    ∃ t t', g.tables[k]? = some t ∧ g'.tables[k]? = some t' ∧ t'.market = t.market
      ∧ (Inv t.market.mark t.engine → Inv t'.market.mark t'.engine) := by
  obtain ⟨t, a, e1, e2, ht, _, _, _, _, _, h1, h2, rfl⟩ := liquidateFloorG_some h
  exact ⟨t, _, ht, tables_set_self ht _, rfl, fun hi => closeAt_inv h2 (tradeCost_inv h1 hi)⟩

/-- **Away from the floor it is the liquidation it replaces.** When selling the whole position would not be
under the floor, `liquidateFloorG` does exactly what `liquidateG` does: the same state, to the last field. So
`liquidateG_charges`, `liquidateG_equity` and `liquidateG_net` describe every such liquidation in the game. -/
theorem liquidateFloorG_plain {g g' : Game} {now k i : Nat} {t : Table} {a : Account}
    (ht : g.tables[k]? = some t) (ha : t.engine.accounts[i]? = some a)
    (hn : ¬ Rumor.underFloor t.market.curve (now - t.market.openedAt) (net t) (-a.pos))
    (h : liquidateG g now k i = some g') : liquidateFloorG g now k i = some g' := by
  unfold liquidateG at h; unfold liquidateFloorG
  simp only [ht, ha] at h ⊢
  rw [Rumor.sellable_of_not_under hn, Int.sub_self, Int.add_zero]
  exact h

/-- A liquidation with the floor at a table that is not fading leaves it not fading. -/
theorem liquidateFloorG_above {g g' : Game} {now k i : Nat} (h : liquidateFloorG g now k i = some g')
    (ha : AboveFade g now k) : AboveFade g' now k := by
  obtain ⟨t, ht, hl, h0, h1⟩ := ha
  obtain ⟨t2, t', a, a', ht2, ht', _, _, _, hm, hs, hn⟩ := liquidateFloorG_net h
  rw [ht] at ht2; cases ht2
  refine ⟨t', ht', ⟨by rw [hs]; exact hl.1, by rw [hm]; exact hl.2⟩, by rw [hm]; exact h0, ?_⟩
  show Rumor.fadedAt < Rumor.price t'.market.curve (now - t'.market.openedAt) (net t')
  rw [hm, hn, Int.sub_eq_add_neg]
  exact Rumor.floor_keeps_above h0 h1 (Rumor.sellable_ok _ _ _ _)

/-- One thing done at a table: a player trades a size (negative: sells), a seat (an engine account) is
liquidated, or the table is synced. The `soon-perp` binary syncs a table before every trade and before its
liquidations, so all three are here. -/
inductive Step where
  | trade (player : Nat) (size : Int)
  | liquidate (seat : Nat)
  | sync
deriving Repr

/-- Do the steps in order at table `k`, all at the moment `now`. `none` if any of them is refused. -/
def runG (g : Game) (now k : Nat) : List Step → Option Game
  | [] => some g
  | .trade p size :: rest => (tradeG g now p k size).bind (runG · now k rest)
  | .liquidate i :: rest => (liquidateFloorG g now k i).bind (runG · now k rest)
  | .sync :: rest => (syncG g now k).bind (runG · now k rest)

theorem runG_above {now k : Nat} : ∀ (steps : List Step) {g g' : Game}, runG g now k steps = some g' →
    AboveFade g now k → AboveFade g' now k
  | [], g, g', h, ha => by cases h; exact ha
  | .trade p size :: rest, g, g', h, ha => by
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact runG_above rest h2 (tradeG_above h1 ha)
  | .liquidate i :: rest, g, g', h, ha => by
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact runG_above rest h2 (liquidateFloorG_above h1 ha)
  | .sync :: rest, g, g', h, ha => by
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact runG_above rest h2 (syncG_above h1 ha)

/-- **Selling alone cannot close a market.** Take a live table at a moment `now` whose price at net zero is
above 0.5 and whose price is above 0.5 (so a sync right now would leave it live). Then after any sequence of
accepted trades and liquidations at that moment, by any players, of any sizes, of any seats, with syncs
anywhere in between, the table is still live, its price is still above 0.5, and a sync leaves it live: `syncG`
does not mark it faded.

The second hypothesis cannot be dropped: a table that is net short with its price already at or under 0.5 is
marked faded by the next sync with no trade at all, and no trade made it so. When the players are flat or net
long it follows from the first (`selling_cannot_fade_of_net_nonneg`). -/
theorem selling_cannot_fade {g g' : Game} {now k : Nat} {t : Table} (ht : g.tables[k]? = some t) (hl : Live t)
    (h0 : Rumor.fadedAt < Rumor.priceAt t.market now 0) (h1 : Rumor.fadedAt < priceNow t now)
    {steps : List Step} (h : runG g now k steps = some g') :
    ∃ t' g'' t'', g'.tables[k]? = some t' ∧ Live t' ∧ Rumor.fadedAt < priceNow t' now
      ∧ syncG g' now k = some g'' ∧ g''.tables[k]? = some t''
      ∧ t''.market.status = Rumor.Status.live := by
  obtain ⟨t', ht', hl', h0', h1'⟩ := runG_above steps h ⟨t, ht, hl, h0, h1⟩
  have hs : syncG g' now k
      = some { g' with tables := g'.tables.set k { t' with market := Rumor.touch t'.market now (net t') } } := by
    simp [syncG, ht', hl'.1]
  obtain ⟨t'', ht'', hl'', _, _⟩ := syncG_above hs ⟨t', ht', hl', h0', h1'⟩
  exact ⟨t', _, t'', ht', hl', h1', hs, ht'', hl''.2⟩

/-- The same when the players are flat or net long: the price at net zero above 0.5 is then enough. -/
theorem selling_cannot_fade_of_net_nonneg {g g' : Game} {now k : Nat} {t : Table} (ht : g.tables[k]? = some t)
    (hl : Live t) (h0 : Rumor.fadedAt < Rumor.priceAt t.market now 0) (hn : 0 ≤ net t)
    {steps : List Step} (h : runG g now k steps = some g') :
    ∃ t' g'' t'', g'.tables[k]? = some t' ∧ Live t' ∧ Rumor.fadedAt < priceNow t' now
      ∧ syncG g' now k = some g'' ∧ g''.tables[k]? = some t''
      ∧ t''.market.status = Rumor.Status.live :=
  selling_cannot_fade ht hl h0 (Nat.lt_of_lt_of_le h0 (Rumor.price_mono _ _ hn)) h

/-- **A long can always close**, in the game's terms: a sale that leaves the players' net position at or
above zero is never refused by the floor. (The margin rule already lets through every trade that only reduces
a position.) -/
theorem floor_never_stops_a_close (t : Table) (now : Nat) {size : Int} (h : 0 ≤ net t + size) :
    ¬ Rumor.underFloor t.market.curve (now - t.market.openedAt) (net t) size :=
  Rumor.close_not_underFloor _ _ h

end Soon.RumorGame
