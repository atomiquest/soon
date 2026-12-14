/-!
# 128-bit arithmetic on 64-bit words

`Soon/EngineFixed.lean` holds a 128-bit value as one `BitVec 128` and checks its range on the true number.
lean-svm compiles 64-bit words only. This file is the same arithmetic on two `UInt64` words, written as pure
`@[inline]` functions (which lean-svm compiles: `LimbsProgram.lean` is a program that runs them), each with a
theorem tying its result to the number it stands for and its failure to the exact overflow condition.

A checked operation returns `none` exactly when the true result does not fit, as Rust's `checked_add` does.

So far: unsigned 128-bit values (`W128`): add and subtract with overflow reported, compare, min. Signed
128-bit values (`S128`, two's complement): add, subtract, negate, sign test, compare, absolute value, each with
overflow reported, and the conversions between the two.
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

/-! # Signed 128-bit values

Two's complement on the same two words: the top bit of `hi` is the sign. -/

/-- A signed 128-bit value as two words, in two's complement. -/
structure S128 where
  lo : UInt64
  hi : UInt64
deriving DecidableEq, Repr

namespace S128

/-- The same 128 bits, read as unsigned. -/
@[inline] def bits (a : S128) : W128 := ⟨a.lo, a.hi⟩

/-- 128 bits, read as signed. -/
@[inline] def ofBits (w : W128) : S128 := ⟨w.lo, w.hi⟩

/-- The integer the two words stand for. -/
def toInt (a : S128) : Int :=
  if a.bits.toNat < 2 ^ 127 then (a.bits.toNat : Int) else (a.bits.toNat : Int) - 2 ^ 128

/-- The two words of an integer in `[-2^127, 2^127)` (of its low 128 bits, otherwise). -/
def ofInt (x : Int) : S128 := ofBits (W128.ofNat (x % 2 ^ 128).toNat)

/-- The sign test: is the value negative? -/
@[inline] def isNeg (a : S128) : Bool := decide (0x8000000000000000 ≤ a.hi)

@[inline] def isZero (a : S128) : Bool := a.lo == 0 && a.hi == 0

/-- The most negative value, `-2^127`: the one value whose negation does not fit. -/
@[inline] def isMin (a : S128) : Bool := a.lo == 0 && a.hi == 0x8000000000000000

theorem bits_ofBits (w : W128) : (ofBits w).bits = w := rfl

theorem toInt_range (a : S128) : -(2 ^ 127) ≤ a.toInt ∧ a.toInt < 2 ^ 127 := by
  have := a.bits.toNat_lt
  unfold toInt; split <;> omega

/-- The sign test, the unsigned reading and the integer, in the two cases there are. Every proof about a
signed operation starts here. -/
theorem sign_cases (a : S128) :
    (isNeg a = false ∧ a.bits.toNat < 2 ^ 127 ∧ a.toInt = (a.bits.toNat : Int)) ∨
    (isNeg a = true ∧ 2 ^ 127 ≤ a.bits.toNat ∧ a.toInt = (a.bits.toNat : Int) - 2 ^ 128) := by
  have h1 := a.lo.toNat_lt; have h2 := a.hi.toNat_lt
  have e : (0x8000000000000000 ≤ a.hi) ↔ 2 ^ 127 ≤ a.bits.toNat := by
    simp only [bits, W128.toNat, UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega
  unfold isNeg toInt
  by_cases h : 2 ^ 127 ≤ a.bits.toNat
  · right; exact ⟨by simpa using e.mpr h, h, by rw [ite_eq_right (by omega)]⟩
  · left; exact ⟨by simpa using fun h' => h (e.mp h'), by omega, by rw [ite_eq_left (by omega)]⟩

/-- The sign test is the sign of the integer. -/
theorem isNeg_iff (a : S128) : isNeg a = true ↔ a.toInt < 0 := by
  have := a.bits.toNat_lt
  rcases sign_cases a with ⟨h, _, e⟩ | ⟨h, _, e⟩ <;> simp only [h, Bool.false_eq_true, false_iff, true_iff] <;> omega

theorem isZero_iff (a : S128) : isZero a = true ↔ a.toInt = 0 := by
  have h := W128.isZero_iff a.bits
  have := a.bits.toNat_lt
  have e : isZero a = W128.isZero a.bits := rfl
  rw [e, h]
  rcases sign_cases a with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> omega

theorem isMin_iff (a : S128) : isMin a = true ↔ a.toInt = -(2 ^ 127) := by
  have h1 := a.lo.toNat_lt; have h2 := a.hi.toNat_lt
  have e : isMin a = true ↔ a.bits.toNat = 2 ^ 127 := by
    simp only [isMin, bits, W128.toNat, Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat]
    omega
  have := a.bits.toNat_lt
  rw [e]
  rcases sign_cases a with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> omega

/-- Two values that stand for the same integer are the same two words. -/
theorem toInt_inj {a b : S128} (h : a.toInt = b.toInt) : a = b := by
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  have e : a.bits = b.bits := W128.toNat_inj (by unfold toInt at h; split at h <;> split at h <;> omega)
  cases a; cases b; simp only [bits, W128.mk.injEq] at e; simp [e.1, e.2]

theorem toInt_ofInt {x : Int} (h1 : -(2 ^ 127) ≤ x) (h2 : x < 2 ^ 127) : (ofInt x).toInt = x := by
  unfold toInt ofInt
  rw [bits_ofBits, W128.toNat_ofNat (by omega)]
  split <;> omega

theorem ofInt_toInt (a : S128) : ofInt a.toInt = a :=
  toInt_inj (toInt_ofInt (toInt_range a).1 (toInt_range a).2)

/-- What reading 128 bits as signed does to the number: it is the same modulo `2^128`. -/
theorem toInt_ofBits (w : W128) :
    (ofBits w).toInt = if w.toNat < 2 ^ 127 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 128 := rfl

/-! ## Add, subtract, negate -/

/-- Checked addition. The wrapped sum overflowed exactly when both operands have one sign and the result has
the other. -/
@[inline] def add? (a b : S128) : Option S128 :=
  let r := ofBits (W128.addC a.bits b.bits).1
  let bad := if isNeg a then (if isNeg b then !isNeg r else false) else (if isNeg b then false else isNeg r)
  if bad then none else some r

/-- Checked subtraction. The wrapped difference overflowed exactly when the operands have different signs and
the result does not have the sign of `a`. -/
@[inline] def sub? (a b : S128) : Option S128 :=
  let r := ofBits (W128.subB a.bits b.bits).1
  let bad := if isNeg a then (if isNeg b then false else !isNeg r) else (if isNeg b then isNeg r else false)
  if bad then none else some r

/-- Checked negation: `none` exactly for `-2^127`. -/
@[inline] def neg? (a : S128) : Option S128 :=
  if isMin a then none else some (ofBits (W128.subB ⟨0, 0⟩ a.bits).1)

/-- The absolute value as an unsigned number. It always fits: `|-2^127| = 2^127 < 2^128`. -/
@[inline] def natAbs (a : S128) : W128 := if isNeg a then (W128.subB ⟨0, 0⟩ a.bits).1 else a.bits

/-- Checked absolute value as a signed number: `none` exactly for `-2^127`. -/
@[inline] def abs? (a : S128) : Option S128 :=
  if isMin a then none else some (ofBits (natAbs a))

/-- The unsigned reading of 128 bits read as signed is those bits. -/
theorem sign_cases_ofBits (w : W128) :
    (isNeg (ofBits w) = false ∧ w.toNat < 2 ^ 127 ∧ (ofBits w).toInt = (w.toNat : Int)) ∨
    (isNeg (ofBits w) = true ∧ 2 ^ 127 ≤ w.toNat ∧ (ofBits w).toInt = (w.toNat : Int) - 2 ^ 128) :=
  sign_cases (ofBits w)

theorem add?_ok {a b r : S128} (h : add? a b = some r) : r.toInt = a.toInt + b.toInt := by
  have s := W128.addC_spec a.bits b.bits
  have := (W128.addC a.bits b.bits).1.toNat_lt
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold add? at h
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    rcases sign_cases_ofBits (W128.addC a.bits b.bits).1 with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [ha, hb, hr, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq,
      Option.some.injEq] at h <;>
    (subst h; split at s <;> omega)

/-- Addition fails exactly when the sum is outside `[-2^127, 2^127)`. -/
theorem add?_none_iff (a b : S128) :
    add? a b = none ↔ a.toInt + b.toInt < -(2 ^ 127) ∨ 2 ^ 127 ≤ a.toInt + b.toInt := by
  have s := W128.addC_spec a.bits b.bits
  have := (W128.addC a.bits b.bits).1.toNat_lt
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold add?
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    rcases sign_cases_ofBits (W128.addC a.bits b.bits).1 with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [ha, hb, hr, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq,
      true_iff, false_iff] <;>
    (split at s <;> omega)

theorem sub?_ok {a b r : S128} (h : sub? a b = some r) : r.toInt = a.toInt - b.toInt := by
  have s := W128.subB_spec a.bits b.bits
  have := (W128.subB a.bits b.bits).1.toNat_lt
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold sub? at h
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    rcases sign_cases_ofBits (W128.subB a.bits b.bits).1 with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [ha, hb, hr, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq,
      Option.some.injEq] at h <;>
    (subst h; split at s <;> omega)

/-- Subtraction fails exactly when the difference is outside `[-2^127, 2^127)`. -/
theorem sub?_none_iff (a b : S128) :
    sub? a b = none ↔ a.toInt - b.toInt < -(2 ^ 127) ∨ 2 ^ 127 ≤ a.toInt - b.toInt := by
  have s := W128.subB_spec a.bits b.bits
  have := (W128.subB a.bits b.bits).1.toNat_lt
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold sub?
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    rcases sign_cases_ofBits (W128.subB a.bits b.bits).1 with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [ha, hb, hr, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq,
      true_iff, false_iff] <;>
    (split at s <;> omega)

/-- `0 - a` on 128 bits, as numbers. -/
theorem zero_sub_toNat (w : W128) :
    (W128.subB ⟨0, 0⟩ w).1.toNat = if w.toNat = 0 then 0 else 2 ^ 128 - w.toNat := by
  have s := W128.subB_spec ⟨0, 0⟩ w
  have := (W128.subB ⟨0, 0⟩ w).1.toNat_lt; have := w.toNat_lt
  have z : (⟨0, 0⟩ : W128).toNat = 0 := rfl
  rw [z] at s
  split <;> split at s <;> omega

theorem neg?_ok {a r : S128} (h : neg? a = some r) : r.toInt = -a.toInt := by
  have z := zero_sub_toNat a.bits
  have := a.bits.toNat_lt
  unfold neg? at h; split at h
  · cases h
  · rename_i hm; cases h
    have hm' : a.toInt ≠ -(2 ^ 127) := fun e => hm ((isMin_iff a).mpr e)
    rcases sign_cases a with ⟨_, _, ea⟩ | ⟨_, _, ea⟩ <;>
      rcases sign_cases_ofBits (W128.subB ⟨0, 0⟩ a.bits).1 with ⟨_, _, er⟩ | ⟨_, _, er⟩ <;>
      (split at z <;> omega)

/-- Negation fails exactly for `-2^127`. -/
theorem neg?_none_iff (a : S128) : neg? a = none ↔ a.toInt = -(2 ^ 127) := by
  unfold neg?; split
  · rename_i hm; simp only [true_iff]; exact (isMin_iff a).mp hm
  · rename_i hm; simp only [reduceCtorEq, false_iff]; exact fun e => hm ((isMin_iff a).mpr e)

/-- The unsigned absolute value is the absolute value of the integer. -/
theorem natAbs_toNat (a : S128) : (natAbs a).toNat = a.toInt.natAbs := by
  have z := zero_sub_toNat a.bits
  have := a.bits.toNat_lt
  unfold natAbs
  rcases sign_cases a with ⟨h, _, ea⟩ | ⟨h, _, ea⟩ <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
  · omega
  · split at z <;> omega

theorem abs?_ok {a r : S128} (h : abs? a = some r) : r.toInt = a.toInt.natAbs := by
  have n := natAbs_toNat a
  have := (natAbs a).toNat_lt
  unfold abs? at h; split at h
  · cases h
  · rename_i hm; cases h
    have hm' : a.toInt ≠ -(2 ^ 127) := fun e => hm ((isMin_iff a).mpr e)
    have := toInt_range a
    rcases sign_cases_ofBits (natAbs a) with ⟨_, _, er⟩ | ⟨_, _, er⟩ <;> omega

/-- The signed absolute value fails exactly for `-2^127`. -/
theorem abs?_none_iff (a : S128) : abs? a = none ↔ a.toInt = -(2 ^ 127) := by
  unfold abs?; split
  · rename_i hm; simp only [true_iff]; exact (isMin_iff a).mp hm
  · rename_i hm; simp only [reduceCtorEq, false_iff]; exact fun e => hm ((isMin_iff a).mpr e)

/-! ## Compare -/

/-- Signed less-than: a negative value is below a non-negative one; with equal signs, compare the bits. -/
@[inline] def lt (a b : S128) : Bool :=
  if isNeg a then (if isNeg b then W128.lt a.bits b.bits else true)
  else (if isNeg b then false else W128.lt a.bits b.bits)

@[inline] def le (a b : S128) : Bool :=
  if isNeg a then (if isNeg b then W128.le a.bits b.bits else true)
  else (if isNeg b then false else W128.le a.bits b.bits)

theorem lt_iff (a b : S128) : lt a b = true ↔ a.toInt < b.toInt := by
  have l := W128.lt_iff a.bits b.bits
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold lt
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, true_iff, false_iff, l] <;> omega

theorem le_iff (a b : S128) : le a b = true ↔ a.toInt ≤ b.toInt := by
  have l := W128.le_iff a.bits b.bits
  have := a.bits.toNat_lt; have := b.bits.toNat_lt
  unfold le
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;> rcases sign_cases b with ⟨hb, _, eb⟩ | ⟨hb, _, eb⟩ <;>
    simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, true_iff, false_iff, l] <;> omega

/-! ## Between unsigned and signed -/

/-- An unsigned value as a signed one: `none` exactly when it is `2^127` or more. -/
@[inline] def ofW? (w : W128) : Option S128 := if isNeg (ofBits w) then none else some (ofBits w)

/-- A signed value as an unsigned one: `none` exactly when it is negative. -/
@[inline] def toW? (a : S128) : Option W128 := if isNeg a then none else some a.bits

theorem ofW?_ok {w : W128} {r : S128} (h : ofW? w = some r) : r.toInt = (w.toNat : Int) := by
  unfold ofW? at h
  rcases sign_cases_ofBits w with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [hr, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, Option.some.injEq] at h
  subst h; exact er

theorem ofW?_none_iff (w : W128) : ofW? w = none ↔ 2 ^ 127 ≤ w.toNat := by
  unfold ofW?
  rcases sign_cases_ofBits w with ⟨hr, _, er⟩ | ⟨hr, _, er⟩ <;>
    simp only [hr, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, true_iff, false_iff] <;> omega

theorem toW?_ok {a : S128} {w : W128} (h : toW? a = some w) : (w.toNat : Int) = a.toInt := by
  unfold toW? at h
  rcases sign_cases a with ⟨ha, _, ea⟩ | ⟨ha, _, ea⟩ <;>
    simp only [ha, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, Option.some.injEq] at h
  subst h; exact ea.symm

theorem toW?_none_iff (a : S128) : toW? a = none ↔ a.toInt < 0 := by
  unfold toW?; rw [← isNeg_iff]
  cases h : isNeg a <;> simp

end S128

end Soon.Limbs
