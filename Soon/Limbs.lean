/-!
# 128-bit arithmetic on 64-bit words

`Soon/EngineFixed.lean` holds a 128-bit value as one `BitVec 128` and checks its range on the true number.
lean-svm compiles 64-bit words only. This file is the same arithmetic on two `UInt64` words, written as pure
`@[inline]` functions (which lean-svm compiles: `LimbsProgram.lean` is a program that runs them), each with a
theorem tying its result to the number it stands for and its failure to the exact overflow condition.

A checked operation returns `none` exactly when the true result does not fit, as Rust's `checked_add` does.

This part: unsigned 128-bit values (`W128`). Add and subtract with overflow reported, compare, min.
-/

namespace Soon.Limbs

/-- An unsigned 128-bit value as two words: `hi × 2^64 + lo`. -/
structure W128 where
  lo : UInt64
  hi : UInt64
deriving DecidableEq, Repr

namespace W128

/-- The number the two words stand for. -/
def toNat (a : W128) : Nat := a.hi.toNat * 2 ^ 64 + a.lo.toNat

/-- The two words of a number below `2^128` (of its low 128 bits, otherwise). -/
def ofNat (n : Nat) : W128 := ⟨UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64)⟩

end W128

/-- Word arithmetic as arithmetic on numbers, for `omega`. -/
macro "limb_omega" : tactic => `(tactic| (
  simp only [W128.toNat, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub,
    UInt64.reduceToNat, Nat.reducePow, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    ← UInt64.toNat_inj] at * <;> omega))

namespace W128

theorem toNat_lt (a : W128) : a.toNat < 2 ^ 128 := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt; unfold toNat; omega

/-- Two values that stand for the same number are the same two words. -/
theorem toNat_inj {a b : W128} (h : a.toNat = b.toNat) : a = b := by
  have := a.lo.toNat_lt; have := b.lo.toNat_lt
  cases a; cases b
  simp only [toNat] at *
  simp only [mk.injEq, ← UInt64.toNat_inj]
  omega

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 128) : (ofNat n).toNat = n := by
  simp only [toNat, ofNat, UInt64.toNat_ofNat']
  omega

theorem ofNat_toNat (a : W128) : ofNat a.toNat = a := toNat_inj (toNat_ofNat a.toNat_lt)

/-! ## Add -/

/-- The sum modulo `2^128`, and whether it carried out of 128 bits. -/
@[inline] def addC (a b : W128) : W128 × Bool :=
  let lo := a.lo + b.lo
  let c : UInt64 := if lo < a.lo then 1 else 0
  let h1 := a.hi + b.hi
  let hi := h1 + c
  (⟨lo, hi⟩, h1 < a.hi || hi < h1)

/-- Checked addition: `none` exactly when the sum does not fit in 128 bits. -/
@[inline] def add? (a b : W128) : Option W128 :=
  if (addC a b).2 then none else some (addC a b).1

/-- The wrapped sum and the carry are the true sum: `sum = result + carry × 2^128`. -/
theorem addC_spec (a b : W128) :
    (addC a b).1.toNat + (if (addC a b).2 = true then 2 ^ 128 else 0) = a.toNat + b.toNat := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt; have := b.lo.toNat_lt; have := b.hi.toNat_lt
  unfold addC
  by_cases hc : a.lo + b.lo < a.lo <;> simp only [hc, ↓reduceIte] <;> split <;> limb_omega

theorem add?_ok {a b r : W128} (h : add? a b = some r) : r.toNat = a.toNat + b.toNat := by
  have s := addC_spec a b
  unfold add? at h; split at h
  · cases h
  · rename_i hc; cases h; simp only [hc] at s; simpa using s

/-- Addition fails exactly on overflow. -/
theorem add?_none_iff (a b : W128) : add? a b = none ↔ 2 ^ 128 ≤ a.toNat + b.toNat := by
  have s := addC_spec a b
  have := (addC a b).1.toNat_lt
  unfold add?; split
  · rename_i hc; simp only [hc, ↓reduceIte] at s; simp only [true_iff]; omega
  · rename_i hc; simp only [hc] at s; simp only [reduceCtorEq, false_iff]
    simp at s; omega

/-! ## Subtract -/

/-- The difference modulo `2^128`, and whether it borrowed (`b > a`). -/
@[inline] def subB (a b : W128) : W128 × Bool :=
  let lo := a.lo - b.lo
  let c : UInt64 := if a.lo < b.lo then 1 else 0
  let h1 := a.hi - b.hi
  let hi := h1 - c
  (⟨lo, hi⟩, a.hi < b.hi || h1 < c)

/-- Checked subtraction: `none` exactly when `b > a`. -/
@[inline] def sub? (a b : W128) : Option W128 :=
  if (subB a b).2 then none else some (subB a b).1

/-- The wrapped difference and the borrow are the true difference: `a + borrow × 2^128 = result + b`. -/
theorem subB_spec (a b : W128) :
    a.toNat + (if (subB a b).2 = true then 2 ^ 128 else 0) = (subB a b).1.toNat + b.toNat := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt; have := b.lo.toNat_lt; have := b.hi.toNat_lt
  unfold subB
  by_cases hc : a.lo < b.lo <;> simp only [hc, ↓reduceIte] <;> split <;> limb_omega

theorem sub?_ok {a b r : W128} (h : sub? a b = some r) : r.toNat = a.toNat - b.toNat ∧ b.toNat ≤ a.toNat := by
  have s := subB_spec a b
  unfold sub? at h; split at h
  · cases h
  · rename_i hc; cases h; simp only [hc] at s; simp at s; omega

/-- Subtraction fails exactly on underflow. -/
theorem sub?_none_iff (a b : W128) : sub? a b = none ↔ a.toNat < b.toNat := by
  have s := subB_spec a b
  have := (subB a b).1.toNat_lt; have := a.toNat_lt
  unfold sub?; split
  · rename_i hc; simp only [hc, ↓reduceIte] at s; simp only [true_iff]; omega
  · rename_i hc; simp only [hc] at s; simp only [reduceCtorEq, false_iff]
    simp at s; omega

/-! ## Compare -/

@[inline] def lt (a b : W128) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)

@[inline] def le (a b : W128) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo ≤ b.lo)

@[inline] def isZero (a : W128) : Bool := a.lo == 0 && a.hi == 0

/-- The smaller of two values. -/
@[inline] def min (a b : W128) : W128 := if le a b then a else b

theorem lt_iff (a b : W128) : lt a b = true ↔ a.toNat < b.toNat := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt; have := b.lo.toNat_lt; have := b.hi.toNat_lt
  unfold lt; limb_omega

theorem le_iff (a b : W128) : le a b = true ↔ a.toNat ≤ b.toNat := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt; have := b.lo.toNat_lt; have := b.hi.toNat_lt
  unfold le; limb_omega

theorem isZero_iff (a : W128) : isZero a = true ↔ a.toNat = 0 := by
  have := a.lo.toNat_lt; have := a.hi.toNat_lt
  unfold isZero; limb_omega

theorem eq_iff (a b : W128) : a = b ↔ a.toNat = b.toNat := ⟨fun h => h ▸ rfl, toNat_inj⟩

theorem min_toNat (a b : W128) : (min a b).toNat = Nat.min a.toNat b.toNat := by
  unfold min; split
  · rename_i h; exact (Nat.min_eq_left ((le_iff a b).mp h)).symm
  · rename_i h
    have : ¬ a.toNat ≤ b.toNat := fun h' => h ((le_iff a b).mpr h')
    exact (Nat.min_eq_right (by omega)).symm

end W128

end Soon.Limbs
