import Soon.Rumor

/-!
# The SOON index: proofs

Theorems about the definitions in `Soon/Rumor.lean` (`docs/soon-perp.md` is the design). That file is not
changed here: where a statement asked for turned out false for the definitions as written, this file says so
next to it, with an example that evaluates.

## Part 1: the bleed

The bleed is the fraction of the line that is left: it starts at one, halves every half-life, and never goes
up.
-/

namespace Soon.Rumor

/-- What the bleed is at the start of the half-life that `t` falls in: one, halved once per half-life gone. -/
def bleedBase (half t : Nat) : Nat := unit / 2 ^ (t / half)

theorem bleed_eq (half t : Nat) :
    bleed half t = bleedBase half t - bleedBase half t * (t % half) / (2 * half) := rfl

/-- The bleed never exceeds its value at the start of the current half-life. -/
theorem bleed_le_base (half t : Nat) : bleed half t ≤ bleedBase half t := by
  rw [bleed_eq]; exact Nat.sub_le _ _

theorem bleedBase_le_unit (half t : Nat) : bleedBase half t ≤ unit := Nat.div_le_self _ _

/-- The bleed is at most one. -/
theorem bleed_le_unit (half t : Nat) : bleed half t ≤ unit :=
  Nat.le_trans (bleed_le_base half t) (bleedBase_le_unit half t)

/-- Nothing has bled away when the market opens. -/
theorem bleed_zero (half : Nat) : bleed half 0 = unit := by
  simp [bleed_eq, bleedBase]

/-- After `n` whole half-lives the bleed is one over `2^n` (rounded down to a millionth). -/
theorem bleed_at_halvings (half n : Nat) (h : 0 < half) : bleed half (n * half) = unit / 2 ^ n := by
  rw [bleed_eq]
  simp [bleedBase, Nat.mul_div_cancel _ h]

/-- Within a half-life the bleed loses at most half of what it started the half-life with. -/
theorem half_base_le_bleed {half : Nat} (h : 0 < half) (t : Nat) : bleedBase half t / 2 ≤ bleed half t := by
  rw [bleed_eq]
  have hr : t % half < half := Nat.mod_lt _ h
  have hle : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t / 2 := by
    have h1 : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t * half / (2 * half) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt hr))
    have h2 : bleedBase half t * half / (2 * half) = bleedBase half t / 2 :=
      Nat.mul_div_mul_right _ _ h
    omega
  omega

/-- A later half-life starts from at most half of where the one before it started. -/
theorem bleedBase_halves {half t t' : Nat} (hq : t / half < t' / half) :
    bleedBase half t' ≤ bleedBase half t / 2 := by
  unfold bleedBase
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hq) (Nat.pow_pos (by decide))

/-- **The bleed never goes up.** -/
theorem bleed_antitone {half t t' : Nat} (h : 0 < half) (ht : t ≤ t') : bleed half t' ≤ bleed half t := by
  have hq : t / half ≤ t' / half := Nat.div_le_div_right ht
  rcases Nat.lt_or_ge (t / half) (t' / half) with hlt | hge
  · -- a later half-life: it starts at or below half of this one's start, which this one never goes under
    exact Nat.le_trans (bleed_le_base half t')
      (Nat.le_trans (bleedBase_halves hlt) (half_base_le_bleed h t))
  · -- the same half-life: the same start, and more of it gone
    have he : t / half = t' / half := Nat.le_antisymm hq hge
    have hb : bleedBase half t' = bleedBase half t := by unfold bleedBase; rw [he]
    have hm : t % half ≤ t' % half := by
      have e1 := Nat.div_add_mod t half
      have e2 := Nat.div_add_mod t' half
      rw [he] at e1
      omega
    rw [bleed_eq, bleed_eq, hb]
    have : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t * (t' % half) / (2 * half) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)
    omega

end Soon.Rumor
