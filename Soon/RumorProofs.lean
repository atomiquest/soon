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

/-! ## Part 2: the line, the price, the cost of one trade -/

/-! ### Rounding up -/

/-- What a cost is divided by: twice a million cubed. -/
theorem costDen_eq : ((2 * unit * unit * unit : Nat) : Int) = 2000000000000000000 := by decide

/-- Rounding up never gives less than the exact value. -/
theorem le_cdiv_mul (x : Int) : x ≤ 2000000000000000000 * cdiv x (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

/-- Rounding the parts up and adding gives at least the whole rounded up. -/
theorem cdiv_add_le (x y : Int) :
    cdiv (x + y) (2 * unit * unit * unit) ≤ cdiv x (2 * unit * unit * unit) + cdiv y (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

theorem cdiv_nonneg {x : Int} (h : 0 ≤ x) : 0 ≤ cdiv x (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

theorem cdiv_mono {x y : Int} (h : x ≤ y) : cdiv x (2 * unit * unit * unit) ≤ cdiv y (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

/-! ### The area under the line -/

/-- The area in terms of the level where the trade starts: `(2 × level + slope × size) × size`. -/
theorem area2_eq_level (c : Curve) (n s : Int) :
    area2 c n s = (2 * levelE c n + (c.slope : Int) * s) * s := by
  unfold area2 levelE
  congr 1
  rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (c.slope : Int) 2 n]
  omega

/-- **The area adds up**: going from `n` to `n + a` and then on to `n + a + b` is going from `n` to
`n + a + b`. So before rounding, the cost of a trade does not depend on how it is split. -/
theorem area2_add (c : Curve) (n a b : Int) : area2 c n a + area2 c (n + a) b = area2 c n (a + b) := by
  unfold area2
  generalize 2 * (c.opening : Int) * (unit : Int) = k
  generalize (c.slope : Int) = sl
  rw [Int.two_mul n, Int.two_mul (n + a)]
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

theorem area2_zero (c : Curve) (n : Int) : area2 c n 0 = 0 := by simp [area2]

/-- Selling back what was just bought covers exactly the same area. -/
theorem area2_back (c : Curve) (n s : Int) : area2 c (n + s) (-s) = -area2 c n s := by
  have h := area2_add c n s (-s)
  rw [Int.add_right_neg, area2_zero] at h
  omega

/-- Buying, from a position where the level is not negative, covers a non-negative area. -/
theorem area2_nonneg {c : Curve} {n s : Int} (hn : 0 ≤ levelE c n) (hs : 0 ≤ s) : 0 ≤ area2 c n s := by
  rw [area2_eq_level]
  exact Int.mul_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg _) hs)) hs

/-! ### The cost of a trade -/

/-- **Splitting a trade never makes it cheaper.** (It can cost a millionth more per piece, from rounding.) -/
theorem cost_split (c : Curve) (t : Nat) (n a b : Int) :
    cost c t n (a + b) ≤ cost c t n a + cost c t (n + a) b := by
  unfold cost
  rw [← area2_add c n a b, Int.mul_add]
  exact cdiv_add_le _ _

/-- The fee is never negative: what a player pays in all is at least the cost. -/
theorem fee_nonneg_pay (c : Curve) (t : Nat) (n s : Int) : cost c t n s ≤ pay c t n s := by
  unfold pay
  have := Int.natCast_nonneg (fee (cost c t n s))
  omega

/-- **Buy now, sell the same amount later (or at once): you never get back more than you paid**, even before
the fee. -/
theorem round_trip {c : Curve} {t t' : Nat} {n s : Int} (h : 0 < c.half) (ht : t ≤ t')
    (hn : 0 ≤ levelE c n) (hs : 0 ≤ s) : 0 ≤ cost c t n s + cost c t' (n + s) (-s) := by
  have hA := area2_nonneg hn hs
  have hb : (bleed c.half t' : Int) ≤ (bleed c.half t : Int) := Int.ofNat_le.mpr (bleed_antitone h ht)
  have hXY : (bleed c.half t' : Int) * area2 c n s ≤ (bleed c.half t : Int) * area2 c n s :=
    Int.mul_le_mul_of_nonneg_right hb hA
  unfold cost
  rw [area2_back, Int.mul_neg]
  generalize (bleed c.half t : Int) * area2 c n s = X at hXY ⊢
  generalize (bleed c.half t' : Int) * area2 c n s = Y at hXY ⊢
  unfold cdiv; rw [costDen_eq]; omega

/-! ### The price -/

theorem levelE_mono (c : Curve) {net net' : Int} (h : net ≤ net') : levelE c net ≤ levelE c net' := by
  unfold levelE
  have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg c.slope)
  omega

/-- **The price never passes 99**, whatever the time, at any position the line allows. -/
theorem price_le (c : Curve) (t : Nat) {net : Int} (h : allowed c net) : price c t net ≤ maxLevel := by
  have hb : (bleed c.half t : Int) ≤ (unit : Int) := Int.ofNat_le.mpr (bleed_le_unit c.half t)
  have h2 := Int.mul_le_mul hb h.2 h.1 (Int.natCast_nonneg unit)
  unfold price
  generalize (bleed c.half t : Int) * levelE c net = X at h2 ⊢
  simp only [unit, maxLevel] at h2 ⊢
  omega

/-- So trading alone can never take the price to 100: only a ruling does. -/
theorem price_lt_top (c : Curve) (t : Nat) {net : Int} (h : allowed c net) : price c t net < top := by
  have := price_le c t h
  simp only [maxLevel, top, unit] at this ⊢
  omega

/-- **Left alone, the price only falls.** -/
theorem price_antitone {c : Curve} {t t' : Nat} (net : Int) (h : 0 < c.half) (ht : t ≤ t') :
    price c t' net ≤ price c t net := by
  have hb : (bleed c.half t' : Int) ≤ (bleed c.half t : Int) := Int.ofNat_le.mpr (bleed_antitone h ht)
  unfold price
  apply Nat.div_le_div_right
  by_cases hl : levelE c net < 0
  · -- a negative level prices at zero at every time
    have e : ((bleed c.half t' : Int) * levelE c net).toNat = 0 :=
      Int.toNat_eq_zero.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega))
    rw [e]; exact Nat.zero_le _
  · exact Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_right hb (by omega))

/-- **Buying raises the price, selling lowers it.** -/
theorem price_mono (c : Curve) (t : Nat) {net net' : Int} (h : net ≤ net') : price c t net ≤ price c t net' := by
  unfold price
  apply Nat.div_le_div_right
  exact Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left (levelE_mono c h) (Int.natCast_nonneg _))

end Soon.Rumor
