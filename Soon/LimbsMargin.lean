import Soon.Limbs

/-!
# The margin comparison on 64-bit words

The fourth part of the limb arithmetic (`Soon/Limbs.lean` has the rest): the product of two 128-bit values
with overflow reported, and from it the engine's margin check. At the end, the two steps the engine operations
still need: subtraction that stops at zero, and the equity sum.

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

/-! # What the engine operations still need

Two more steps used by `Soon/EngineLimbs.lean`. -/

/-- Subtraction that stops at zero, as `Nat` subtraction does. -/
@[inline] def tsub (a b : W128) : W128 :=
  match W128.sub? a b with
  | some r => r
  | none => ⟨0, 0⟩

theorem tsub_toNat (a b : W128) : (tsub a b).toNat = a.toNat - b.toNat := by
  unfold tsub
  cases h : W128.sub? a b with
  | some r => exact (W128.sub?_ok h).1
  | none =>
    have := (W128.sub?_none_iff a b).mp h
    have z : (⟨0, 0⟩ : W128).toNat = 0 := (W128.isZero_iff ⟨0, 0⟩).mp rfl
    simp only [z]; omega

/-! ## Equity: capital + PnL + mark in one checked step

`EngineFixed` checks only the total, so the limb version may not fail on an intermediate sum. The two signed
terms are each shifted by `2^127` to make them unsigned, the three are added with their carries, and the
total is read back: it fits a signed 128-bit value exactly when the shifted sum is in `[2^127, 2^128 + 2^127)`. -/

/-- A signed value shifted up by `2^127`, as an unsigned one: the top bit flipped. -/
@[inline] def flip (a : S128) : W128 := ⟨a.lo, a.hi + 0x8000000000000000⟩

theorem flip_toNat (a : S128) : ((flip a).toNat : Int) = a.toInt + 2 ^ 127 := by
  have h1 := a.lo.toNat_lt; have h2 := a.hi.toNat_lt
  rcases S128.sign_cases a with ⟨_, hb, e⟩ | ⟨_, hb, e⟩ <;>
    (simp only [flip, S128.bits, W128.toNat, UInt64.toNat_add, UInt64.reduceToNat] at *; omega)

/-- `capital + pnl + m` as a signed 128-bit value, when the total fits.

Written on single words, with every carry a value of its own. A first version added the three 128-bit values
with `W128.addC` twice; lean-svm compiled that to code that failed on 0 + 0 + 0 (kit `v0.2.0`, lean-svm
`0b534f9`). This form compiles to code that agrees with Rust. -/
@[inline] def equity? (capital : W128) (pnl m : S128) : Option S128 :=
  let l1 := capital.lo + pnl.lo
  let k1 : UInt64 := if l1 < capital.lo then 1 else 0
  let l2 := l1 + m.lo
  let k2 : UInt64 := if l2 < l1 then 1 else 0
  let t1 := capital.hi + (pnl.hi + 0x8000000000000000)
  let t2 := t1 + (m.hi + 0x8000000000000000)
  let t3 := t2 + (k1 + k2)
  let c1 := decide (t1 < capital.hi)
  let c2 := decide (t2 < t1)
  let c3 := decide (t3 < t2)
  let one := (c1 && !c2 && !c3) || (!c1 && c2 && !c3) || (!c1 && !c2 && c3)
  let zero := !c1 && !c2 && !c3
  let neg := decide (0x8000000000000000 ≤ t3)
  if (one && !neg) || (zero && neg) then some ⟨l2, t3⟩ else none

/-- Three words added: the wrapped sum and the two carries are the true sum. -/
private theorem lo3 (x y z : UInt64) :
    (x + y + z).toNat +
        ((if x + y < x then (1 : UInt64) else 0) + (if x + y + z < x + y then (1 : UInt64) else 0)).toNat * 2 ^ 64 =
      x.toNat + y.toNat + z.toNat ∧
    ((if x + y < x then (1 : UInt64) else 0) + (if x + y + z < x + y then (1 : UInt64) else 0)).toNat ≤ 2 := by
  have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt
  by_cases g1 : x + y < x <;> by_cases g2 : x + y + z < x + y <;>
    simp only [g1, g2, ↓reduceIte, UInt64.reduceAdd, UInt64.reduceToNat] <;>
    (simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at g1 g2 ⊢; omega)

/-- Four words added (the last one small): the wrapped sum and the three carries are the true sum. -/
private theorem hi4 (a b c k : UInt64) :
    (a + b + c + k).toNat +
        ((if a + b < a then 1 else 0) + (if a + b + c < a + b then 1 else 0) +
          (if a + b + c + k < a + b + c then 1 else 0)) * 2 ^ 64 =
      a.toNat + b.toNat + c.toNat + k.toNat := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := k.toNat_lt
  by_cases g1 : a + b < a <;> by_cases g2 : a + b + c < a + b <;> by_cases g3 : a + b + c + k < a + b + c <;>
    simp only [g1, g2, g3, ↓reduceIte] <;>
    (simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at g1 g2 g3 ⊢; omega)

/-- The sign test and the integer of a signed value, from its two words. -/
private theorem words_toInt (lo hi : UInt64) :
    (decide (0x8000000000000000 ≤ hi) = decide (2 ^ 63 ≤ hi.toNat)) ∧
    (hi.toNat < 2 ^ 63 → (S128.mk lo hi).toInt = ((hi.toNat * 2 ^ 64 + lo.toNat : Nat) : Int)) ∧
    (2 ^ 63 ≤ hi.toNat → (S128.mk lo hi).toInt = ((hi.toNat * 2 ^ 64 + lo.toNat : Nat) : Int) - 2 ^ 128) := by
  have hl := lo.toNat_lt; have hh := hi.toNat_lt
  refine ⟨decide_eq_decide.mpr (by simp [UInt64.le_iff_toNat_le]), fun h => ?_, fun h => ?_⟩
  · rcases S128.sign_cases ⟨lo, hi⟩ with ⟨_, hb, e⟩ | ⟨_, hb, e⟩ <;>
      (simp only [S128.bits, W128.toNat] at hb e; omega)
  · rcases S128.sign_cases ⟨lo, hi⟩ with ⟨_, hb, e⟩ | ⟨_, hb, e⟩ <;>
      (simp only [S128.bits, W128.toNat] at hb e; omega)

private theorem equity_core (capital : W128) (pnl m : S128) :
    (∀ r, equity? capital pnl m = some r → r.toInt = (capital.toNat : Int) + pnl.toInt + m.toInt) ∧
    (equity? capital pnl m = none ↔
      (capital.toNat : Int) + pnl.toInt + m.toInt < -(2 ^ 127) ∨
        2 ^ 127 ≤ (capital.toNat : Int) + pnl.toInt + m.toInt) := by
  have f1 := flip_toNat pnl; have f2 := flip_toNat m
  have r1 := S128.toInt_range pnl; have r2 := S128.toInt_range m
  obtain ⟨eL, hK⟩ := lo3 capital.lo pnl.lo m.lo
  simp only [flip, W128.toNat] at f1 f2
  have cap : capital.toNat = capital.hi.toNat * 2 ^ 64 + capital.lo.toNat := rfl
  rw [cap]
  simp only [equity?]
  generalize pnl.hi + 0x8000000000000000 = fp at *
  generalize m.hi + 0x8000000000000000 = fm at *
  generalize pnl.toInt = P at *
  generalize m.toInt = M at *
  generalize ((if capital.lo + pnl.lo < capital.lo then (1 : UInt64) else 0) +
    (if capital.lo + pnl.lo + m.lo < capital.lo + pnl.lo then (1 : UInt64) else 0)) = K at *
  have eH := hi4 capital.hi fp fm K
  generalize capital.lo + pnl.lo + m.lo = l2 at *
  generalize capital.hi + fp + fm + K = t3 at *
  obtain ⟨kn, kp, kq⟩ := words_toInt l2 t3
  rw [kn]
  have b1 := l2.toNat_lt; have b2 := t3.toNat_lt
  -- One equation says it all: the total is the two result words, plus `2^128` for each carry, less `2^128`.
  generalize hC : ((if capital.hi + fp < capital.hi then 1 else 0) +
    (if capital.hi + fp + fm < capital.hi + fp then 1 else 0) +
    (if t3 < capital.hi + fp + fm then 1 else 0) : Nat) = C at eH
  have total : ((capital.hi.toNat * 2 ^ 64 + capital.lo.toNat : Nat) : Int) + P + M =
      ((t3.toNat * 2 ^ 64 + l2.toNat : Nat) : Int) + ((C : Int) - 1) * 2 ^ 128 := by omega
  generalize ((capital.hi.toNat * 2 ^ 64 + capital.lo.toNat : Nat) : Int) + P + M = T at total ⊢
  clear eH eL f1 f2 cap r1 r2 hK
  rcases Nat.lt_or_ge t3.toNat (2 ^ 63) with g6 | g6
  · have e := kp g6
    have g6' : ¬ (2 ^ 63 ≤ t3.toNat) := by omega
    clear kp kq kn
    by_cases g3 : capital.hi + fp < capital.hi <;> by_cases g4 : capital.hi + fp + fm < capital.hi + fp <;>
      by_cases g5 : t3 < capital.hi + fp + fm <;>
      simp only [g3, g4, g5, g6', ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, reduceCtorEq, Option.some.injEq, false_iff, true_iff,
        forall_eq', false_implies, implies_true, true_and] at hC ⊢ <;>
      omega
  · have e := kq g6
    clear kp kq kn
    by_cases g3 : capital.hi + fp < capital.hi <;> by_cases g4 : capital.hi + fp + fm < capital.hi + fp <;>
      by_cases g5 : t3 < capital.hi + fp + fm <;>
      simp only [g3, g4, g5, g6, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, reduceCtorEq, Option.some.injEq, false_iff, true_iff,
        forall_eq', false_implies, implies_true, true_and] at hC ⊢ <;>
      omega

theorem equity?_ok {capital : W128} {pnl m r : S128} (h : equity? capital pnl m = some r) :
    r.toInt = (capital.toNat : Int) + pnl.toInt + m.toInt := (equity_core capital pnl m).1 r h

theorem equity?_none_iff (capital : W128) (pnl m : S128) :
    equity? capital pnl m = none ↔
      (capital.toNat : Int) + pnl.toInt + m.toInt < -(2 ^ 127) ∨
        2 ^ 127 ≤ (capital.toNat : Int) + pnl.toInt + m.toInt := (equity_core capital pnl m).2

end Soon.Limbs
