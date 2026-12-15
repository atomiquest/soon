import Soon.RumorGame

/-!
# Claims, bonds and disputes: who says a post turned out real

In `Soon/RumorGame.lean` only the moderator rules a post real. This file lets any player make that call and
puts money behind it.

- **A claim.** A player says a live market's post is real and posts a **bond**. One open claim per market.
- **A dispute.** Within the **window**, any other player may dispute it by posting the same bond.
- **Unchallenged.** If the window passes with no dispute, the claim stands: the market is ruled real, and the
  claimant gets the bond back plus a finder's reward.
- **Disputed.** The moderator decides. Whoever was right gets both bonds (the claimant also gets the finder's
  reward, and the market is ruled real). The market carries on if the claim was wrong.
- **The moderator may also decide an undisputed claim at any time**: right, as above; wrong, and the bond is
  gone.
- **If the market ends some other way** (it fades, or is removed) while a claim is open, the bonds go back.

How the money is kept: a bond is destroyed when it is posted (taken from the wallet and counted as burned) and
created again when it is paid out. So the game's `Conserved` holds at every moment with no escrow account, and
`held` records exactly what the court owes back. `Balanced` says `held` is the sum of the open claims' bonds;
every operation is proven to keep both.

Not from Percolator: this is the game's own rule, in the style of an optimistic oracle.
-/

namespace Soon.Court

open Soon Soon.RumorGame
open Soon.Table (sum_set startBalance)

/-- The bond for a claim, and for a dispute: 500 play USDC. -/
def bond : Nat := 500000000

/-- The reward for a claim that stands: 250 play USDC, created by the mint like the spotter bonus. -/
def finder : Nat := 250000000

/-- How long a claim can be disputed: 6 hours. -/
def window : Nat := 21600

/-! ## Taking from and paying into a wallet -/

/-- Take `amt` from a wallet and destroy it. -/
def debit (g : Game) (p amt : Nat) : Option Game :=
  match g.wallets[p]? with
  | some w => if amt ≤ w then some { g with wallets := g.wallets.set p (w - amt), burned := g.burned + amt } else none
  | none => none

/-- Create `amt` and pay it into a wallet. -/
def credit (g : Game) (p amt : Nat) : Option Game :=
  match g.wallets[p]? with
  | some w => some { g with wallets := g.wallets.set p (w + amt), minted := g.minted + amt }
  | none => none

theorem debit_conserved {g g' : Game} {p amt : Nat} (h : debit g p amt = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold debit at h; split at h
  · rename_i w hw; split at h
    · cases h; simp only [Conserved] at hc ⊢; have := sum_set (w - amt) hw; omega
    · cases h
  · cases h

theorem credit_conserved {g g' : Game} {p amt : Nat} (h : credit g p amt = some g') (hc : Conserved g) :
    Conserved g' := by
  unfold credit at h; split at h
  · rename_i w hw; cases h; simp only [Conserved] at hc ⊢; have := sum_set (w + amt) hw; omega
  · cases h

theorem debit_tables {g g' : Game} {p amt : Nat} (h : debit g p amt = some g') : g'.tables = g.tables := by
  unfold debit at h; split at h
  · split at h <;> cases h; rfl
  · cases h

theorem credit_tables {g g' : Game} {p amt : Nat} (h : credit g p amt = some g') : g'.tables = g.tables := by
  unfold credit at h; split at h
  · cases h; rfl
  · cases h

/-! ## The court -/

structure Claim where
  claimant : Nat
  madeAt : Nat
  disputer : Option Nat
deriving Repr, DecidableEq

/-- The game, plus one slot per market for an open claim, plus what the court owes back. -/
structure Court where
  game : Game
  claims : List (Option Claim)
  held : Nat
deriving Repr

/-- What the court holds for a claim: one bond, or two once it is disputed. -/
def owed : Option Claim → Nat
  | none => 0
  | some c => if c.disputer.isSome then 2 * bond else bond

/-- The court holds exactly the bonds of the open claims. -/
def Balanced (c : Court) : Prop := c.held = (c.claims.map owed).sum

def empty : Court := ⟨RumorGame.empty, [], 0⟩

/-- Apply a game operation that neither opens a market nor touches a claim. -/
def lift (c : Court) (f : Game → Option Game) : Option Court := (f c.game).map (fun g => { c with game := g })

/-- Open a market: the game's `openTable`, and an empty claim slot for it. -/
def openMarket (c : Court) (now : Nat) (curve : Rumor.Curve) (spotter : Nat) : Option Court :=
  (openTable c.game now curve spotter).map (fun g => { c with game := g, claims := c.claims ++ [none] })

/-- A player claims that a live market's post is real, and posts the bond. -/
def claim (c : Court) (now p k : Nat) : Option Court :=
  match c.game.tables[k]?, c.claims[k]? with
  | some t, some none =>
    if Live t then
      (debit c.game p bond).map (fun g =>
        { game := g, claims := c.claims.set k (some ⟨p, now, none⟩), held := c.held + bond })
    else none
  | _, _ => none

/-- Another player disputes an open, undisputed claim within the window, and posts the same bond. -/
def dispute (c : Court) (now p k : Nat) : Option Court :=
  match c.claims[k]? with
  | some (some cl) =>
    if cl.disputer = none ∧ p ≠ cl.claimant ∧ now < cl.madeAt + window then
      (debit c.game p bond).map (fun g =>
        { game := g, claims := c.claims.set k (some { cl with disputer := some p }), held := c.held + bond })
    else none
  | _ => none

/-- The claim on market `k` stands: the market is ruled real (everything settles at 100) and the claimant is
paid everything held for the claim plus the finder's reward. -/
def uphold (c : Court) (k : Nat) : Option Court :=
  match c.claims[k]? with
  | some (some cl) =>
    ((ruleG c.game k).bind (credit · cl.claimant (owed (some cl) + finder))).map (fun g =>
      { game := g, claims := c.claims.set k none, held := c.held - owed (some cl) })
  | _ => none

/-- An undisputed claim whose window has passed stands by itself. -/
def expire (c : Court) (now k : Nat) : Option Court :=
  match c.claims[k]? with
  | some (some cl) => if cl.disputer = none ∧ cl.madeAt + window ≤ now then uphold c k else none
  | _ => none

/-- The moderator finds the claim wrong: the disputer, if there is one, is paid both bonds; otherwise the
claimant's bond is simply gone. The market carries on. -/
def reject (c : Court) (k : Nat) : Option Court :=
  match c.claims[k]? with
  | some (some cl) =>
    match cl.disputer with
    | some d =>
      (credit c.game d (2 * bond)).map (fun g =>
        { game := g, claims := c.claims.set k none, held := c.held - owed (some cl) })
    | none => some { c with claims := c.claims.set k none, held := c.held - owed (some cl) }
  | _ => none

/-- The market ended some other way while a claim was open: every bond goes back to who posted it. -/
def refund (c : Court) (k : Nat) : Option Court :=
  match c.claims[k]? with
  | some (some cl) =>
    match cl.disputer with
    | some d =>
      ((credit c.game cl.claimant bond).bind (credit · d bond)).map (fun g =>
        { game := g, claims := c.claims.set k none, held := c.held - owed (some cl) })
    | none =>
      (credit c.game cl.claimant bond).map (fun g =>
        { game := g, claims := c.claims.set k none, held := c.held - owed (some cl) })
  | _ => none

/-- A new season: only when the court holds nothing. -/
def seasonReset (c : Court) : Option Court :=
  if c.held = 0 then (RumorGame.seasonReset c.game).map (fun g => ⟨g, [], 0⟩) else none

/-! ## Proofs -/

theorem empty_ok : Conserved empty.game ∧ Balanced empty := ⟨empty_conserved, rfl⟩

theorem owed_none : owed none = 0 := by simp [owed]

theorem owed_open {cl : Claim} (h : cl.disputer = none) : owed (some cl) = bond := by simp [owed, h]

theorem owed_disputed (cl : Claim) (p : Nat) : owed (some { cl with disputer := some p }) = 2 * bond := by
  simp [owed]

/-- Setting a claim slot changes the sum of what is owed by exactly the difference. -/
theorem owed_set {cs : List (Option Claim)} {k : Nat} {old : Option Claim} (new : Option Claim)
    (h : cs[k]? = some old) : ((cs.set k new).map owed).sum + owed old = (cs.map owed).sum + owed new := by
  rw [List.map_set]
  exact sum_set _ (by rw [List.getElem?_map, h]; rfl)

theorem lift_conserved {c c' : Court} {f : Game → Option Game} (h : lift c f = some c')
    (hf : ∀ g g', f g = some g' → Conserved g → Conserved g') (hc : Conserved c.game) : Conserved c'.game := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact hf _ _ hg hc

theorem lift_balanced {c c' : Court} {f : Game → Option Game} (h : lift c f = some c') (hb : Balanced c) :
    Balanced c' := by
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact hb

theorem openMarket_conserved {c c' : Court} {now : Nat} {curve : Rumor.Curve} {s : Nat}
    (h : openMarket c now curve s = some c') (hc : Conserved c.game) : Conserved c'.game := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact openTable_conserved hg hc

theorem openMarket_balanced {c c' : Court} {now : Nat} {curve : Rumor.Curve} {s : Nat}
    (h : openMarket c now curve s = some c') (hb : Balanced c) : Balanced c' := by
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Balanced] at hb ⊢; simp [List.sum_append, owed, hb]

theorem claim_conserved {c c' : Court} {now p k : Nat} (h : claim c now p k = some c')
    (hc : Conserved c.game) : Conserved c'.game := by
  unfold claim at h; split at h
  · split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact debit_conserved hg hc
    · cases h
  · cases h

theorem claim_balanced {c c' : Court} {now p k : Nat} (h : claim c now p k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold claim at h; split at h
  · rename_i t ht hk; split at h
    · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Balanced] at hb ⊢
      have := owed_set (some ⟨p, now, none⟩) hk
      rw [owed_open (cl := ⟨p, now, none⟩) rfl, owed_none] at this
      omega
    · cases h
  · cases h

theorem dispute_conserved {c c' : Court} {now p k : Nat} (h : dispute c now p k = some c')
    (hc : Conserved c.game) : Conserved c'.game := by
  unfold dispute at h; split at h
  · split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact debit_conserved hg hc
    · cases h
  · cases h

theorem dispute_balanced {c c' : Court} {now p k : Nat} (h : dispute c now p k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold dispute at h; split at h
  · rename_i cl hk; split at h
    · rename_i hcond
      obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Balanced] at hb ⊢
      have := owed_set (some { cl with disputer := some p }) hk
      rw [owed_disputed cl p, owed_open hcond.1] at this
      omega
    · cases h
  · cases h

theorem uphold_conserved {c c' : Court} {k : Nat} (h : uphold c k = some c') (hc : Conserved c.game) :
    Conserved c'.game := by
  unfold uphold at h; split at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
    exact credit_conserved h2 (ruleG_conserved h1 hc)
  · cases h

/-- What the court owes for one open claim is part of what it holds. -/
theorem owed_le_held {c : Court} {k : Nat} {cl : Option Claim} (hb : Balanced c) (hk : c.claims[k]? = some cl) :
    owed cl ≤ c.held := by
  simp only [Balanced] at hb
  have := owed_set none hk
  rw [owed_none] at this; omega

theorem uphold_balanced {c c' : Court} {k : Nat} (h : uphold c k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold uphold at h; split at h
  · rename_i cl hk
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
    have hle := owed_le_held hb hk
    simp only [Balanced] at hb ⊢
    have := owed_set none hk
    rw [owed_none] at this; omega
  · cases h

theorem expire_conserved {c c' : Court} {now k : Nat} (h : expire c now k = some c') (hc : Conserved c.game) :
    Conserved c'.game := by
  unfold expire at h; split at h
  · split at h
    · exact uphold_conserved h hc
    · cases h
  · cases h

theorem expire_balanced {c c' : Court} {now k : Nat} (h : expire c now k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold expire at h; split at h
  · split at h
    · exact uphold_balanced h hb
    · cases h
  · cases h

theorem reject_conserved {c c' : Court} {k : Nat} (h : reject c k = some c') (hc : Conserved c.game) :
    Conserved c'.game := by
  unfold reject at h; split at h
  · split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact credit_conserved hg hc
    · cases h; exact hc
  · cases h

theorem reject_balanced {c c' : Court} {k : Nat} (h : reject c k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold reject at h; split at h
  · rename_i cl hk
    have hle := owed_le_held hb hk
    have hs := owed_set none hk
    rw [owed_none] at hs
    simp only [Balanced] at hb ⊢
    split at h
    · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
      show c.held - owed (some cl) = (List.map owed (c.claims.set k none)).sum
      omega
    · cases h
      show c.held - owed (some cl) = (List.map owed (c.claims.set k none)).sum
      omega
  · cases h

theorem refund_conserved {c c' : Court} {k : Nat} (h : refund c k = some c') (hc : Conserved c.game) :
    Conserved c'.game := by
  unfold refund at h; split at h
  · split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
      exact credit_conserved h2 (credit_conserved h1 hc)
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact credit_conserved hg hc
  · cases h

theorem refund_balanced {c c' : Court} {k : Nat} (h : refund c k = some c') (hb : Balanced c) :
    Balanced c' := by
  unfold refund at h; split at h
  · rename_i cl hk
    have hle := owed_le_held hb hk
    have hs := owed_set none hk
    rw [owed_none] at hs
    simp only [Balanced] at hb ⊢
    split at h
    · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
      show c.held - owed (some cl) = (List.map owed (c.claims.set k none)).sum
      omega
    · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
      show c.held - owed (some cl) = (List.map owed (c.claims.set k none)).sum
      omega
  · cases h

theorem seasonReset_ok {c c' : Court} (h : seasonReset c = some c') : Conserved c'.game ∧ Balanced c' := by
  unfold seasonReset at h; split at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨seasonReset_conserved hg, rfl⟩
  · cases h

/-- **A claim never pays out more than was posted for it, plus the finder's reward.** Upholding pays the
claimant what is held for the claim and the reward; rejecting pays the disputer what is held; refunding pays
each their own bond. (Read off the definitions: `uphold` credits `owed + finder`, `reject` credits `2 × bond`
only when two bonds are held, `refund` credits one `bond` per poster.) This theorem states the first. -/
theorem uphold_pays {c c' : Court} {k : Nat} {cl : Claim} (hk : c.claims[k]? = some (some cl))
    (h : uphold c k = some c') :
    ∃ g1, ruleG c.game k = some g1 ∧ credit g1 cl.claimant (owed (some cl) + finder) = some c'.game := by
  unfold uphold at h; rw [hk] at h; simp only at h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
  exact ⟨g1, h1, h2⟩

end Soon.Court
