import Kit
open LeanSVM Kit

/-! A pair whose second part is `x || y`, used twice: lean-svm refuses to compile it. See docs/lean-svm-bugs.md; run by scripts/lean-svm-bugs.sh. Never deployed. -/
namespace Repro.Bug3

/-- A sum and whether it wrapped. -/
@[inline] def addC (a b : UInt64) : UInt64 × Bool :=
  let s := a + b
  (s, s < a || s < b)

/-- 100 + b + c, + 10 if the first addition wrapped, + 20 if the second did. -/
@[inline] def f (a b c : UInt64) : UInt64 :=
  let s1 := addC a 0x8000000000000000
  let s2 := addC s1.1 0x8000000000000000
  b + c + (if s1.2 then 10 else 0) + (if s2.2 then 20 else 0) + 100

#eval f 0 0 0  -- 120

/-- The same with one comparison in place of `||` (a workaround here: one is enough for a wrapped sum). -/
@[inline] def addC' (a b : UInt64) : UInt64 × Bool := (a + b, a + b < a)

@[inline] def fixed (a b c : UInt64) : UInt64 :=
  let s1 := addC' a 0x8000000000000000
  let s2 := addC' s1.1 0x8000000000000000
  b + c + (if s1.2 then 10 else 0) + (if s2.2 then 20 else 0) + 100

#eval fixed 0 0 0  -- 120

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (f (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16))

def entryFixed (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (fixed (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16))

end Repro.Bug3
