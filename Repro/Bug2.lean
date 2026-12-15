import Kit
open LeanSVM Kit

/-! Two additions with carry, one after the other: the compiled program loses the second carry. See docs/lean-svm-bugs.md; run by scripts/lean-svm-bugs.sh. Never deployed. -/
namespace Repro.Bug2

structure W where
  lo : UInt64
  hi : UInt64

/-- A 128-bit sum on two words, and whether it overflowed. -/
@[inline] def addC (a b : W) : W × Bool :=
  let lo := a.lo + b.lo
  let c : UInt64 := if lo < a.lo then 1 else 0
  let h1 := a.hi + b.hi
  let hi := h1 + c
  (⟨lo, hi⟩, h1 < a.hi || hi < h1)

/-- 100 + the low word of the sum, + 10 if the first addition overflowed, + 20 if the second did. -/
@[inline] def f (a b c : UInt64) : UInt64 :=
  let s1 := addC ⟨a, 0⟩ ⟨b, 0x8000000000000000⟩
  let s2 := addC s1.1 ⟨c, 0x8000000000000000⟩
  s2.1.lo + (if s1.2 then 10 else 0) + (if s2.2 then 20 else 0) + 100

#eval f 0 0 0  -- 120

/-- The same on single words, every carry a value of its own, no pair (the workaround). -/
@[inline] def fixed (a b c : UInt64) : UInt64 :=
  let l1 := a + b
  let k1 : UInt64 := if l1 < a then 1 else 0
  let l2 := l1 + c
  let k2 : UInt64 := if l2 < l1 then 1 else 0
  let t1 : UInt64 := 0x8000000000000000 + k1
  let t2 := t1 + 0x8000000000000000
  let t3 := t2 + k2
  l2 + (if decide (t2 < t1) || decide (t3 < t2) then 20 else 0) + 100

#eval fixed 0 0 0  -- 120

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (f (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16))

def entryFixed (input : Ptr) : SolanaM Unit := do
  let (out, ix, _) ← Input.parseStrict1 input
  AccountView.writeDataU64 out 0 (fixed (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16))

end Repro.Bug2
