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
open Soon.Lite (closeAt closeAt_inv playersNet)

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
                exact ⟨t, i, a0, e, a, ht, hi, ha0, hcond.1, hcond.2, he, ha, hok, rfl⟩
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
  obtain ⟨t, t', i, au, al, ht, ht', _, _, _, _, hl, _, hl', _⟩ := tradeG_charges h
  refine ⟨t, t', ht, ht', ?_⟩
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
  obtain ⟨t, t', a, al, e1, ht, ht', _, ha, hl, _, _, _, h2, _, hl'⟩ := liquidateG_charges h
  obtain ⟨a', ha', hp, _, _⟩ := Lite.closeAt_flat h2
  refine ⟨t, t', a, a', ht, ht', ha, ha', hp, ?_⟩
  simp only [net, playersNet, hl, hl', Option.map_some, Option.getD_some, moved, settle]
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

end Soon.RumorGame
