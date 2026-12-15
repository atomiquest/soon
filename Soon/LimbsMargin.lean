import Soon.Limbs

/-!
# The margin comparison on 64-bit words

The fourth part of the limb arithmetic (`Soon/Limbs.lean` has the rest): the product of two 128-bit values
with overflow reported, and from it the engine's margin check.

Two notes for whoever edits this file.

How `marginOk?` is written matters to the compiler. It chains its two sides with `Option.bind`. An earlier
version passed the two optional sides to a helper function that matched on them, and lean-svm compiled that to
code that answered "yes" where the answer is "no" (kit `v0.2.0`, lean-svm `0b534f9`): the two sides were
computed correctly, the comparison of them was not. `scripts/limbs-test.sh` caught it. The theorems here are
about the Lean function; they say nothing about what a compiler makes of it, which is why that test exists.

How the proofs are written matters to Lean. Never `split`, `simp` or `cases` on a `match` whose subject is one
of these products: Lean then computes through `mulWide` on open terms, runs for minutes and fails. Name the
product first (`generalize`, or `Option.bind_eq_some_iff`) and take cases on the name.
-/

namespace Soon.Limbs

/-! ## Which way the comparison is done

`marginOk` asks whether `|position| × price × bps ≤ equity × 10000 × 1000000` and `0 ≤ equity`. In general
neither side fits 128 bits. `Soon/EngineFixed.lean` forms each side as a `u128` and reports overflow if one
does not fit, so that is what is done here: each side is formed in 128 bits, with overflow reported exactly
when the true product is `2^128` or more. No wider intermediate is needed for that, and a comparison that
avoided the products would accept inputs the fixed-width engine refuses, so it would not be the same
operation. Within the engine's bounds the left side is at most `1e14 × 1e12 × 1e4 = 1e30`, which fits. -/

/-- The product of two 128-bit values, when it fits 128 bits. -/
@[inline] def mul128? (c p : W128) : Option W128 :=
  match mulWord? c.lo p with
  | none => none
  | some r1 =>
    match mulWord? c.hi p with
    | none => none
    | some r2 => if r2.hi == 0 then W128.add? r1 ⟨0, r2.lo⟩ else none

private theorem mul128_sum (c p : W128) :
    c.toNat * p.toNat = c.hi.toNat * p.toNat * 2 ^ 64 + c.lo.toNat * p.toNat := by
  rw [W128.toNat, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64), ← Nat.mul_assoc]

theorem mul128?_ok {c p r : W128} (h : mul128? c p = some r) : r.toNat = c.toNat * p.toNat := by
  rw [mul128_sum]
  simp only [mul128?] at h
  split at h
  · cases h
  · rename_i r1 h1
    split at h
    · cases h
    · rename_i r2 h2
      split at h
      · rename_i hz
        have e := W128.add?_ok h
        have e1 := mulWord?_ok h1; have e2 := mulWord?_ok h2
        have hz' : r2.hi.toNat = 0 := by simpa [← UInt64.toNat_inj] using hz
        have z : (⟨0, r2.lo⟩ : W128).toNat = r2.toNat * 2 ^ 64 := by
          simp only [W128.toNat, hz', UInt64.reduceToNat]; omega
        rw [e, z, e1, e2, Nat.add_comm]
      · cases h

/-- The product fails exactly when it does not fit 128 bits. -/
theorem mul128?_none_iff (c p : W128) : mul128? c p = none ↔ 2 ^ 128 ≤ c.toNat * p.toNat := by
  rw [mul128_sum]
  simp only [mul128?]
  split
  · rename_i h1
    have := (mulWord?_none_iff c.lo p).mp h1
    simp only [true_iff]; omega
  · rename_i r1 h1
    have e1 := mulWord?_ok h1
    have := r1.toNat_lt
    split
    · rename_i h2
      have := (mulWord?_none_iff c.hi p).mp h2
      simp only [true_iff]; omega
    · rename_i r2 h2
      have e2 := mulWord?_ok h2
      have := r2.lo.toNat_lt
      rw [← e1, ← e2]
      split
      · rename_i hz
        have hz' : r2.hi.toNat = 0 := by simpa [← UInt64.toNat_inj] using hz
        rw [W128.add?_none_iff]
        simp only [W128.toNat, UInt64.reduceToNat]
        simp only [W128.toNat] at *
        omega
      · rename_i hz
        have hz' : r2.hi.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hz
        simp only [true_iff]
        simp only [W128.toNat] at *
        omega

/-- A 128-bit value times `10000 × 1000000`, when it fits 128 bits. -/
@[inline] def mul1e10? (w : W128) : Option W128 := mulWord? 10000000000 w

private theorem ten10 : (10000000000 : UInt64).toNat = 10000000000 := by decide

theorem mul1e10?_ok {w r : W128} (h : mul1e10? w = some r) : r.toNat = 10000000000 * w.toNat := by
  have := mulWord?_ok h; rw [ten10] at this; exact this

theorem mul1e10?_none_iff (w : W128) : mul1e10? w = none ↔ 2 ^ 128 ≤ 10000000000 * w.toNat := by
  have := mulWord?_none_iff 10000000000 w; rw [ten10] at this; exact this

/-- The right side of the comparison, `equity × 10000 × 1000000` with a negative equity counted as 0.
`none` when it does not fit 128 bits. -/
@[inline] def marginAvail? (eq : S128) : Option W128 :=
  if S128.isNeg eq then some ⟨0, 0⟩ else mul1e10? eq.bits

/-- The margin comparison for a position, the account's equity, a price and a margin in basis points.
`none` exactly when one of the two sides does not fit 128 bits. -/
@[inline] def marginOk? (pos eq : S128) (o bps : UInt64) : Option Bool :=
  (mul128? (mulWide o bps) (S128.natAbs pos)).bind fun need =>
    (marginAvail? eq).bind fun avail => some (W128.le need avail && !S128.isNeg eq)

theorem marginAvail?_ok {eq : S128} {a : W128} (h : marginAvail? eq = some a) :
    a.toNat = eq.toInt.toNat * 10000 * 1000000 := by
  have := eq.bits.toNat_lt
  unfold marginAvail? at h
  rcases S128.sign_cases eq with ⟨hn, _, e⟩ | ⟨hn, _, e⟩ <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] at h
  · have := mul1e10?_ok h; omega
  · cases h
    have z : (⟨0, 0⟩ : W128).toNat = 0 := by decide
    omega

theorem marginAvail?_none_iff (eq : S128) :
    marginAvail? eq = none ↔ 2 ^ 128 ≤ eq.toInt.toNat * 10000 * 1000000 := by
  have := eq.bits.toNat_lt
  unfold marginAvail?
  rcases S128.sign_cases eq with ⟨hn, _, e⟩ | ⟨hn, _, e⟩ <;> simp only [hn, ↓reduceIte, Bool.false_eq_true]
  · rw [mul1e10?_none_iff]; omega
  · simp only [reduceCtorEq, false_iff]; omega

/-- The left side, as the number `Soon/Engine.lean`'s `marginOk` uses. -/
private theorem margin_need (pos : S128) (o bps : UInt64) :
    pos.toInt.natAbs * o.toNat * bps.toNat = (mulWide o bps).toNat * (S128.natAbs pos).toNat := by
  rw [mulWide_toNat, S128.natAbs_toNat, Nat.mul_comm (o.toNat * bps.toNat), Nat.mul_assoc]

/-- The comparison on limbs is the engine's margin check: it says yes exactly when
`|position| × price × bps ≤ equity × 10000 × 1000000` and `0 ≤ equity`. -/
theorem marginOk?_ok {pos eq : S128} {o bps : UInt64} {b : Bool} (h : marginOk? pos eq o bps = some b) :
    b = true ↔
      pos.toInt.natAbs * o.toNat * bps.toNat ≤ eq.toInt.toNat * 10000 * 1000000 ∧ 0 ≤ eq.toInt := by
  have hn := S128.isNeg_iff eq
  rw [margin_need]
  unfold marginOk? at h
  obtain ⟨need, hN, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨avail, hA, h⟩ := Option.bind_eq_some_iff.mp h
  have hb : b = (W128.le need avail && !S128.isNeg eq) := by cases h; rfl
  rw [← mul128?_ok hN, ← marginAvail?_ok hA, hb]
  cases hneg : S128.isNeg eq with
  | false =>
    have hpos : 0 ≤ eq.toInt := by
      have : ¬ eq.toInt < 0 := fun c => by have := hn.mpr c; rw [hneg] at this; cases this
      omega
    rw [Bool.not_false, Bool.and_true, W128.le_iff]
    exact ⟨fun c => ⟨c, hpos⟩, fun c => c.1⟩
  | true =>
    have hlt : eq.toInt < 0 := hn.mp hneg
    rw [Bool.not_true, Bool.and_false]
    exact ⟨fun c => (by cases c), fun c => (by omega)⟩

/-- It fails exactly when a side does not fit 128 bits. -/
theorem marginOk?_none_iff (pos eq : S128) (o bps : UInt64) :
    marginOk? pos eq o bps = none ↔
      2 ^ 128 ≤ pos.toInt.natAbs * o.toNat * bps.toNat ∨ 2 ^ 128 ≤ eq.toInt.toNat * 10000 * 1000000 := by
  rw [margin_need, ← mul128?_none_iff, ← marginAvail?_none_iff]
  unfold marginOk?
  generalize mul128? (mulWide o bps) (S128.natAbs pos) = N
  generalize marginAvail? eq = A
  cases N <;> cases A <;> simp

end Soon.Limbs
