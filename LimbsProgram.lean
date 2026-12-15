import Kit
import Soon.Limbs
import Soon.LimbsMargin

/-!
# A program that runs the limb arithmetic

`Soon/Limbs.lean` is pure Lean. This program exists to show that lean-svm compiles it and that the compiled
code computes what Rust's own 128-bit arithmetic computes: `tests/src/bin/limbs.rs` runs it in LiteSVM on edge
cases and random values and compares every result with `u128`.

It is a test program, not part of S👀N's on-chain program, and is never deployed.

Account 0 (writable, owned by this program, 24 bytes of data): the result, as `lo`, `hi`, `flag`.
Instruction data (64 bytes): a u64 tag, then `a.lo`, `a.hi`, `b.lo`, `b.hi`, two more words `c`, `d`, and a
last word the program ignores (the test puts a counter there so that no two transactions are the same).

    tag 0  add?    a + b, flag 1; or flag 0 if it does not fit in 128 bits
    tag 1  sub?    a - b, flag 1; or flag 0 if b > a
    tag 2  lt      flag = a < b
    tag 3  le      flag = a ≤ b
    tag 4  min     the smaller of a and b, flag 1
    tag 5  isZero  flag = (a = 0)

Tags 6 to 15 read the same words as signed (two's complement):

    tag 6   add?    a + b, flag 1; or flag 0 if it does not fit in a signed 128-bit value
    tag 7   sub?    a - b, likewise
    tag 8   neg?    -a, flag 1; or flag 0 for -2^127
    tag 9   abs?    |a| as signed, flag 1; or flag 0 for -2^127
    tag 10  natAbs  |a| as unsigned, flag 1
    tag 11  lt      flag = a < b
    tag 12  le      flag = a ≤ b
    tag 13  isNeg   flag = a < 0
    tag 14  ofW?    unsigned a as signed, flag 1; or flag 0 if a ≥ 2^127
    tag 15  toW?    signed a as unsigned, flag 1; or flag 0 if a < 0

Multiply and divide:

    tag 16  mulWide     a.lo × b.lo as 128 bits, flag 1
    tag 17  mulWord?    b.lo × a, flag 1; or flag 0 if it does not fit in 128 bits
    tag 18  div1e6      a / 1,000,000 rounded down, flag 1
    tag 19  markPnl?    (b.hi − b.lo) × a / 1,000,000 with a signed (b.lo the entry price, b.hi the oracle
                        price), truncated toward zero, flag 1; or flag 0 if the product does not fit
    tag 20  ofSignMag?  a as a magnitude, negative if b.lo ≠ 0, as signed, flag 1; or flag 0 if it does not fit

The margin comparison:

    tag 21  mul128?    a × b, flag 1; or flag 0 if it does not fit in 128 bits
    tag 22  marginOk?  with a the position and b the equity (both signed), c the price and d the margin in
                       basis points: lo = 1 if |a| × c × d ≤ b × 10000 × 1000000 and b ≥ 0, else 0, flag 1;
                       or flag 0 if a side does not fit in 128 bits

What the engine operations still need:

    tag 23  equity?  a + b + (c, d) with a unsigned and b and (c, d) signed, as signed, flag 1; or flag 0 if
                     the total does not fit a signed 128-bit value (an intermediate sum may not fit: that is
                     not a failure)
    tag 24  tsub     a - b, or 0 if b > a, flag 1
-/

namespace LimbsProgram

open LeanSVM Kit Soon.Limbs

@[inline] def put (out : AccountView) (r : W128) (flag : UInt64) : SolanaM Unit := do
  AccountView.writeDataU64 out 0 r.lo
  AccountView.writeDataU64 out 8 r.hi
  AccountView.writeDataU64 out 16 flag

@[inline] def putOpt (out : AccountView) (r : Option W128) : SolanaM Unit :=
  match r with
  | some v => put out v 1
  | none => put out ⟨0, 0⟩ 0

@[inline] def putOptS (out : AccountView) (r : Option S128) : SolanaM Unit :=
  match r with
  | some v => put out v.bits 1
  | none => put out ⟨0, 0⟩ 0

@[inline] def putBool (out : AccountView) (b : Bool) : SolanaM Unit :=
  put out ⟨0, 0⟩ (if b then 1 else 0)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, progId) ← Input.parseStrict1 input
  requireWritable out
  requireOwner out progId Err.illegalOwner
  let len ← AccountView.dataLen out
  SolanaM.require (len == 24) Err.invalidAccountData
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  let tag ← loadU64 ix.ptr 0
  let a : W128 := ⟨← loadU64 ix.ptr 8, ← loadU64 ix.ptr 16⟩
  let b : W128 := ⟨← loadU64 ix.ptr 24, ← loadU64 ix.ptr 32⟩
  let c ← loadU64 ix.ptr 40
  let d ← loadU64 ix.ptr 48
  let sa : S128 := S128.ofBits a
  let sb : S128 := S128.ofBits b
  if tag == 0 then putOpt out (W128.add? a b)
  else if tag == 1 then putOpt out (W128.sub? a b)
  else if tag == 2 then putBool out (W128.lt a b)
  else if tag == 3 then putBool out (W128.le a b)
  else if tag == 4 then put out (W128.min a b) 1
  else if tag == 5 then putBool out (W128.isZero a)
  else if tag == 6 then putOptS out (S128.add? sa sb)
  else if tag == 7 then putOptS out (S128.sub? sa sb)
  else if tag == 8 then putOptS out (S128.neg? sa)
  else if tag == 9 then putOptS out (S128.abs? sa)
  else if tag == 10 then put out (S128.natAbs sa) 1
  else if tag == 11 then putBool out (S128.lt sa sb)
  else if tag == 12 then putBool out (S128.le sa sb)
  else if tag == 13 then putBool out (S128.isNeg sa)
  else if tag == 14 then putOptS out (S128.ofW? a)
  else if tag == 15 then putOpt out (S128.toW? sa)
  else if tag == 16 then put out (mulWide a.lo b.lo) 1
  else if tag == 17 then putOpt out (mulWord? b.lo a)
  else if tag == 18 then put out (div1e6 a) 1
  else if tag == 19 then putOptS out (markPnl? sa b.lo b.hi)
  else if tag == 20 then putOptS out (ofSignMag? (b.lo != 0) a)
  else if tag == 21 then putOpt out (mul128? a b)
  else if tag == 22 then
    match marginOk? sa sb c d with
    | some ok => put out ⟨if ok then 1 else 0, 0⟩ 1
    | none => put out ⟨0, 0⟩ 0
  else if tag == 23 then putOptS out (equity? a sb ⟨c, d⟩)
  else if tag == 24 then put out (tsub a b) 1
  else SolanaM.require false Err.invalidInstructionData

end LimbsProgram
