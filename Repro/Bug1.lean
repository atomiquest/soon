import Kit
open LeanSVM Kit

/-! Two named optional values, each built by an `if`, matched together: the compiled program reads both contents as 0. See docs/lean-svm-bugs.md; run by scripts/lean-svm-bugs.sh. Never deployed. -/
namespace Repro.Bug1

/-- `a * 1000 + b + 500000` if both are below 100, else 0. -/
@[inline] def f (a b : UInt64) : UInt64 :=
  let x : Option UInt64 := if a < 100 then some a else none
  let y : Option UInt64 := if b < 100 then some b else none
  match x, y with
  | some n, some m => n * 1000 + m + 500000
  | _, _ => 0

#eval f 7 3  -- 507003

/-- The same function with the second value chained by `Option.bind` (the workaround). -/
@[inline] def fixed (a b : UInt64) : UInt64 :=
  ((if a < 100 then some a else none : Option UInt64).bind fun n =>
    (if b < 100 then some b else none : Option UInt64).bind fun m => some (n * 1000 + m + 500000)).getD 0

theorem fixed_eq (a b : UInt64) : fixed a b = f a b := by
  unfold fixed f; by_cases h1 : a < 100 <;> by_cases h2 : b < 100 <;> simp [h1, h2]

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (f (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8))

def entryFixed (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (fixed (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8))

end Repro.Bug1
