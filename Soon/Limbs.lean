/-!
# 128-bit arithmetic on 64-bit words

`Soon/EngineFixed.lean` holds a 128-bit value as one `BitVec 128` and checks its range on the true number.
lean-svm compiles 64-bit words only. This file is the same arithmetic on two `UInt64` words, written as pure
`@[inline]` functions (which lean-svm compiles: `LimbsProgram.lean` is a program that runs them), each with a
theorem tying its result to the number it stands for and its failure to the exact overflow condition.

A checked operation returns `none` exactly when the true result does not fit, as Rust's `checked_add` does.

So far: unsigned 128-bit values (`W128`): add and subtract with overflow reported, compare, min. Signed
128-bit values (`S128`, two's complement): add, subtract, negate, sign test, compare, absolute value, each with
overflow reported, and the conversions between the two. The full product of two words, a word times a 128-bit
value, division by 1,000,000, and from them the mark PnL.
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

/-! # Multiply, and divide by 1,000,000

The mark PnL is `(oracle − entry) × position / 1,000,000`, truncated toward zero. The price difference fits 65
bits with its sign and the position is a signed 128-bit value, so the product can need 192 bits. It is formed
on magnitudes, checked to fit a signed 128-bit value, divided, and given its sign back. -/

/-- The full 128-bit product of two words, by 32-bit halves. -/
@[inline] def mulWide (a b : UInt64) : W128 :=
  let a0 := a % 4294967296
  let a1 := a / 4294967296
  let b0 := b % 4294967296
  let b1 := b / 4294967296
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p00 / 4294967296 + p01 % 4294967296 + p10 % 4294967296
  ⟨p00 % 4294967296 + (mid % 4294967296) * 4294967296,
   p11 + p01 / 4294967296 + p10 / 4294967296 + mid / 4294967296⟩

private theorem half_mul (x y : UInt64) (hx : x.toNat < 4294967296) (hy : y.toNat < 4294967296) :
    (x * y).toNat = x.toNat * y.toNat ∧ x.toNat * y.toNat ≤ 18446744065119617025 := by
  have h : x.toNat * y.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, h⟩
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)

private theorem split_mul (a0 a1 b0 b1 : Nat) :
    (a1 * 4294967296 + a0) * (b1 * 4294967296 + b0) =
      a1 * b1 * 18446744073709551616 + (a0 * b1 + a1 * b0) * 4294967296 + a0 * b0 := by
  have e : (18446744073709551616 : Nat) = 4294967296 * 4294967296 := by decide
  rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_comm 4294967296]
  omega

/-- `mulWide` is the product. -/
theorem mulWide_toNat (a b : UInt64) : (mulWide a b).toNat = a.toNat * b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have ea : a.toNat = (a / 4294967296).toNat * 4294967296 + (a % 4294967296).toNat := by
    simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have eb : b.toNat = (b / 4294967296).toNat * 4294967296 + (b % 4294967296).toNat := by
    simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have a0 : (a % 4294967296).toNat < 4294967296 := by
    simp only [UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have a1 : (a / 4294967296).toNat < 4294967296 := by
    simp only [UInt64.toNat_div, UInt64.reduceToNat]; omega
  have b0 : (b % 4294967296).toNat < 4294967296 := by
    simp only [UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have b1 : (b / 4294967296).toNat < 4294967296 := by
    simp only [UInt64.toNat_div, UInt64.reduceToNat]; omega
  obtain ⟨e00, l00⟩ := half_mul _ _ a0 b0
  obtain ⟨e01, l01⟩ := half_mul _ _ a0 b1
  obtain ⟨e10, l10⟩ := half_mul _ _ a1 b0
  obtain ⟨e11, l11⟩ := half_mul _ _ a1 b1
  have key := split_mul (a % 4294967296).toNat (a / 4294967296).toNat (b % 4294967296).toNat (b / 4294967296).toNat
  rw [← ea, ← eb] at key
  rw [key]
  rw [← e00] at l00 ⊢; rw [← e01] at l01 ⊢; rw [← e10] at l10 ⊢; rw [← e11] at l11 ⊢
  show (W128.mk _ _).toNat = _
  generalize a % 4294967296 * (b % 4294967296) = p00 at *
  generalize a % 4294967296 * (b / 4294967296) = p01 at *
  generalize a / 4294967296 * (b % 4294967296) = p10 at *
  generalize a / 4294967296 * (b / 4294967296) = p11 at *
  simp only [W128.toNat, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.reduceToNat, Nat.reducePow]
  omega

/-- A word times a 128-bit value, when the product fits 128 bits. -/
@[inline] def mulWord? (d : UInt64) (p : W128) : Option W128 :=
  let m0 := mulWide d p.lo
  let m1 := mulWide d p.hi
  let mid := m0.hi + m1.lo
  if m1.hi == 0 && decide (m0.hi ≤ mid) then some ⟨m0.lo, mid⟩ else none

private theorem mulWord_sum (d : UInt64) (p : W128) :
    d.toNat * p.toNat = (mulWide d p.hi).toNat * 2 ^ 64 + (mulWide d p.lo).toNat := by
  rw [mulWide_toNat, mulWide_toNat, W128.toNat, Nat.mul_add, Nat.mul_assoc]

theorem mulWord?_ok {d : UInt64} {p r : W128} (h : mulWord? d p = some r) : r.toNat = d.toNat * p.toNat := by
  have e := mulWord_sum d p
  have h0 := (mulWide d p.lo).lo.toNat_lt; have h1 := (mulWide d p.lo).hi.toNat_lt
  have h2 := (mulWide d p.hi).lo.toNat_lt; have h3 := (mulWide d p.hi).hi.toNat_lt
  simp only [mulWord?] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      ← UInt64.toNat_inj, UInt64.reduceToNat] at hc
    simp only [W128.toNat, UInt64.toNat_add] at e ⊢
    omega
  · cases h

/-- The product fails exactly when it does not fit 128 bits. -/
theorem mulWord?_none_iff (d : UInt64) (p : W128) : mulWord? d p = none ↔ 2 ^ 128 ≤ d.toNat * p.toNat := by
  have e := mulWord_sum d p
  have h0 := (mulWide d p.lo).lo.toNat_lt; have h1 := (mulWide d p.lo).hi.toNat_lt
  have h2 := (mulWide d p.hi).lo.toNat_lt; have h3 := (mulWide d p.hi).hi.toNat_lt
  generalize d.toNat * p.toNat = T at e ⊢
  simp only [mulWord?]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      ← UInt64.toNat_inj, UInt64.reduceToNat] at hc
    simp only [W128.toNat] at e
    simp only [reduceCtorEq, false_iff]
    omega
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      ← UInt64.toNat_inj, UInt64.reduceToNat, not_and] at hc
    simp only [W128.toNat] at e
    simp only [true_iff]
    by_cases z : (mulWide d p.hi).hi.toNat = 0
    · have := hc z; omega
    · omega

/-- A 128-bit value divided by 1,000,000, rounded down: long division in base `2^32`, which needs only 64-bit
divisions because the divisor is below `2^32`. -/
@[inline] def div1e6 (a : W128) : W128 :=
  let qhi := a.hi / 1000000
  let r1 := a.hi % 1000000
  let t1 := r1 * 4294967296 + a.lo / 4294967296
  let q1 := t1 / 1000000
  let r2 := t1 % 1000000
  let t2 := r2 * 4294967296 + a.lo % 4294967296
  ⟨q1 * 4294967296 + t2 / 1000000, qhi⟩

theorem div1e6_toNat (a : W128) : (div1e6 a).toNat = a.toNat / 1000000 := by
  have hl := a.lo.toNat_lt; have hh := a.hi.toNat_lt
  have et1 : (a.hi % 1000000 * 4294967296 + a.lo / 4294967296).toNat =
      a.hi.toNat % 1000000 * 4294967296 + a.lo.toNat / 4294967296 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]
    omega
  show (W128.mk _ _).toNat = _
  generalize a.hi % 1000000 * 4294967296 + a.lo / 4294967296 = t1 at *
  have et2 : (t1 % 1000000 * 4294967296 + a.lo % 4294967296).toNat =
      t1.toNat % 1000000 * 4294967296 + a.lo.toNat % 4294967296 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]
    omega
  generalize t1 % 1000000 * 4294967296 + a.lo % 4294967296 = t2 at *
  have eq : (t1 / 1000000 * 4294967296 + t2 / 1000000).toNat =
      t1.toNat / 1000000 * 4294967296 + t2.toNat / 1000000 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]
    omega
  simp only [W128.toNat, eq, UInt64.toNat_div, UInt64.reduceToNat]
  omega

/-- A magnitude and a sign as a signed 128-bit value, when it fits: below `2^127`, or exactly `2^127` when
negative. -/
@[inline] def ofSignMag? (neg : Bool) (m : W128) : Option S128 :=
  if neg then
    if decide (m.hi < 0x8000000000000000) || (m.hi == 0x8000000000000000 && m.lo == 0) then
      some (S128.ofBits (W128.subB ⟨0, 0⟩ m).1)
    else none
  else if m.hi < 0x8000000000000000 then some (S128.ofBits m) else none

theorem ofSignMag?_ok {neg : Bool} {m : W128} {r : S128} (h : ofSignMag? neg m = some r) :
    r.toInt = if neg then -(m.toNat : Int) else (m.toNat : Int) := by
  have z := S128.zero_sub_toNat m
  have := m.lo.toNat_lt; have := m.hi.toNat_lt
  unfold ofSignMag? at h
  cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
  · split at h
    · rename_i hc; cases h
      simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hc
      rcases S128.sign_cases_ofBits m with ⟨_, _, er⟩ | ⟨_, hm, _⟩
      · exact er
      · simp only [W128.toNat] at hm; omega
    · cases h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
        ← UInt64.toNat_inj, UInt64.reduceToNat] at hc
      have hm : m.toNat ≤ 2 ^ 127 := by simp only [W128.toNat]; omega
      rcases S128.sign_cases_ofBits (W128.subB ⟨0, 0⟩ m).1 with ⟨_, _, er⟩ | ⟨_, _, er⟩ <;>
        (split at z <;> omega)
    · cases h

/-- It fails exactly when the signed value is outside `[-2^127, 2^127)`. -/
theorem ofSignMag?_none_iff (neg : Bool) (m : W128) :
    ofSignMag? neg m = none ↔ if neg then 2 ^ 127 < m.toNat else 2 ^ 127 ≤ m.toNat := by
  have := m.lo.toNat_lt; have := m.hi.toNat_lt
  unfold ofSignMag?
  cases neg <;> simp only [↓reduceIte, Bool.false_eq_true]
  · split
    · rename_i hc
      simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hc
      simp only [reduceCtorEq, false_iff, W128.toNat]; omega
    · rename_i hc
      simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hc
      simp only [true_iff, W128.toNat]; omega
  · split
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
        ← UInt64.toNat_inj, UInt64.reduceToNat] at hc
      simp only [reduceCtorEq, false_iff, W128.toNat]; omega
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
        ← UInt64.toNat_inj, UInt64.reduceToNat, not_or, not_and] at hc
      simp only [true_iff, W128.toNat]
      by_cases e : m.hi.toNat = 9223372036854775808
      · have := hc.2 e; omega
      · omega

/-- The mark PnL of a position: `(oracle − entry) × position / 1,000,000`, truncated toward zero. `none`
exactly when the product does not fit a signed 128-bit value (the quotient then always fits).

The product is formed on magnitudes: `|oracle − entry|` fits one word, `|position|` fits 128 bits unsigned. -/
@[inline] def markPnl? (pos : S128) (entry o : UInt64) : Option S128 :=
  let d := if o < entry then entry - o else o - entry
  let neg := if S128.isNeg pos then !decide (o < entry) else decide (o < entry)
  match mulWord? d (S128.natAbs pos) with
  | none => none
  | some m =>
    match ofSignMag? neg m with
    | none => none
    | some _ => ofSignMag? neg (div1e6 m)

/-- The integer product, as a sign and the product of the magnitudes. -/
private theorem markPnl_sign (pos : S128) (entry o : UInt64) :
    ((o.toNat : Int) - (entry.toNat : Int)) * pos.toInt =
      if (if S128.isNeg pos then !decide (o < entry) else decide (o < entry)) = true
      then -(((if o < entry then entry - o else o - entry).toNat * (S128.natAbs pos).toNat : Nat) : Int)
      else (((if o < entry then entry - o else o - entry).toNat * (S128.natAbs pos).toNat : Nat) : Int) := by
  have hp := S128.natAbs_toNat pos
  have hn := S128.isNeg_iff pos
  rw [hp]
  by_cases hlt : o < entry
  · have hle : o.toNat ≤ entry.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    have hd : (entry - o).toNat = entry.toNat - o.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)
    have e1 : (o.toNat : Int) - (entry.toNat : Int) = -((entry.toNat - o.toNat : Nat) : Int) := by omega
    simp only [hlt, ↓reduceIte, decide_true, Bool.not_true, hd, e1]
    cases hneg : S128.isNeg pos
    · have : 0 ≤ pos.toInt := by
        have : ¬ pos.toInt < 0 := fun h => by have := hn.mpr h; rw [hneg] at this; cases this
        omega
      have e2 : pos.toInt = (pos.toInt.natAbs : Int) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
      rw [Int.neg_mul, ← e2]
    · have : pos.toInt < 0 := hn.mp hneg
      have e2 : pos.toInt = -(pos.toInt.natAbs : Int) := by omega
      simp only [↓reduceIte, Bool.false_eq_true, Int.natCast_mul]
      rw [e2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.natAbs_neg, Int.natAbs_natCast]
  · have hle : entry.toNat ≤ o.toNat := by
      have : ¬ o.toNat < entry.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    have hd : (o - entry).toNat = o.toNat - entry.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)
    have e1 : (o.toNat : Int) - (entry.toNat : Int) = ((o.toNat - entry.toNat : Nat) : Int) := by omega
    simp only [hlt, ↓reduceIte, decide_false, Bool.not_false, hd, e1]
    cases hneg : S128.isNeg pos
    · have : 0 ≤ pos.toInt := by
        have : ¬ pos.toInt < 0 := fun h => by have := hn.mpr h; rw [hneg] at this; cases this
        omega
      have e2 : pos.toInt = (pos.toInt.natAbs : Int) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
      rw [← e2]
    · have : pos.toInt < 0 := hn.mp hneg
      have e2 : pos.toInt = -(pos.toInt.natAbs : Int) := by omega
      simp only [↓reduceIte, Int.natCast_mul]
      rw [e2, Int.mul_neg, Int.natAbs_neg, Int.natAbs_natCast]

private theorem tdiv_signed (neg : Bool) (T : Nat) :
    (if neg = true then -(T : Int) else (T : Int)).tdiv 1000000 =
      if neg = true then -((T / 1000000 : Nat) : Int) else ((T / 1000000 : Nat) : Int) := by
  cases neg <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

/-- The mark PnL on limbs is the mark PnL: the product, divided by 1,000,000 and truncated toward zero. -/
theorem markPnl?_ok {pos : S128} {entry o : UInt64} {r : S128} (h : markPnl? pos entry o = some r) :
    r.toInt = (((o.toNat : Int) - (entry.toNat : Int)) * pos.toInt).tdiv 1000000 := by
  rw [markPnl_sign, tdiv_signed]
  simp only [markPnl?] at h
  split at h
  · cases h
  · rename_i m hm
    split at h
    · cases h
    · have e := ofSignMag?_ok h
      rw [div1e6_toNat, mulWord?_ok hm] at e
      exact e

/-- It fails exactly when the product does not fit a signed 128-bit value. -/
theorem markPnl?_none_iff (pos : S128) (entry o : UInt64) :
    markPnl? pos entry o = none ↔
      ((o.toNat : Int) - (entry.toNat : Int)) * pos.toInt < -(2 ^ 127) ∨
      2 ^ 127 ≤ ((o.toNat : Int) - (entry.toNat : Int)) * pos.toInt := by
  rw [markPnl_sign]
  simp only [markPnl?]
  generalize (if S128.isNeg pos then !decide (o < entry) else decide (o < entry)) = neg
  generalize (if o < entry then entry - o else o - entry) = d
  split
  · rename_i hm
    have := (mulWord?_none_iff d (S128.natAbs pos)).mp hm
    simp only [true_iff]
    cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · rename_i m hm
    have em := mulWord?_ok hm
    have n1 := ofSignMag?_none_iff neg m
    have n2 := ofSignMag?_none_iff neg (div1e6 m)
    rw [div1e6_toNat] at n2
    rw [em] at n1 n2
    split
    · rename_i hs
      have := n1.mp hs
      simp only [true_iff]
      cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> omega
    · rename_i x hs
      have hin : ¬ (if neg = true then 2 ^ 127 < d.toNat * (S128.natAbs pos).toNat
          else 2 ^ 127 ≤ d.toNat * (S128.natAbs pos).toNat) := fun c => by
        rw [n1.mpr c] at hs; cases hs
      constructor
      · intro hq
        have := n2.mp hq
        cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] at this hin ⊢ <;> omega
      · intro hq
        cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] at hq hin ⊢ <;> omega

end Soon.Limbs
