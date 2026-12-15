import Kit
open LeanSVM Kit

/-! A pair that comes out of an `if`: the compiled program reads both parts as 0. See docs/lean-svm-bugs.md; run by scripts/lean-svm-bugs.sh. Never deployed. -/
namespace Repro.Bug2Small

/-- `(b + c, 1)` if `a` is below 10, else `(0, 0)`. -/
@[inline] def f (a b c : UInt64) : UInt64 × UInt64 := if a < 10 then (b + c, 1) else (0, 0)

#eval f 1 2 3  -- (5, 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  let r := f (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16)
  AccountView.writeDataU64 out 0 r.1
  AccountView.writeDataU64 out 8 r.2

/-- The same, with each part an `if` of its own (a workaround). -/
def entryFixed (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let c ← loadU64 ix.ptr 16
  AccountView.writeDataU64 out 0 (if a < 10 then b + c else 0)
  AccountView.writeDataU64 out 8 (if a < 10 then 1 else 0)

end Repro.Bug2Small
