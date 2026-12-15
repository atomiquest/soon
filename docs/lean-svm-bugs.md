# Three lean-svm problems, with minimal reproductions

Prepared for a report to the maintainers of lean-svm and lean-solana-kit. **Not posted anywhere**: posting it
upstream is the owner's decision.

The limb arithmetic (`Soon/Limbs.lean`, `Soon/LimbsMargin.lean`, issue #32) hit three cases where a correct
Lean function did not survive lean-svm: two where the compiled program computes something else than Lean
does, and one where lean-svm refuses to compile. Each is cut down here to a program that depends on nothing
in `Soon/`, only on the kit (`import Kit`, for reading the instruction data and writing the account).

## Versions

| | |
|---|---|
| lean-svm | `0b534f9df7dbb53c39579a1c89f827b26ae20e42` (https://github.com/aeyakovenko/lean-svm) |
| lean-solana-kit | `490190a5da8e195a93a172203863c15a6e5abf7f`, tag `v0.2.0` (https://github.com/Lean-Client/lean-solana-kit) |
| Lean | 4.36.0 (`lean-toolchain`) |
| LiteSVM | 0.18.2 (`tests/Cargo.toml`) |
| Built and run on | Windows 11, 2026-12-15 |

The two hashes are the ones in `lake-manifest.json`.

## How they are run

The reproductions are `Repro/Bug1.lean`, `Repro/Bug2.lean`, `Repro/Bug2Small.lean` and `Repro/Bug3.lean` (a
`lean_lib` in `lakefile.toml` that is not a default target). Each has an `entrypoint` that reads two or
three `u64` words from the instruction data, calls the function `f`, and writes the result to an account's
data; and an `entryFixed` that does the same with the workaround. `tests/src/bin/repro.rs` loads one compiled
program into LiteSVM, sends it the words and prints the account's two words.

    scripts/lean-svm-bugs.sh

It prints what Lean computes (the files' `#eval` lines, as `lake build` reports them) and then, for each
entry point, what the compiled program left in the account. Every reproduction below was built and run this
way; the complete output of the run on 2026-12-15 is at the end.

## 1. Two named optional values matched together: both contents read as 0

```lean
/-- `a * 1000 + b + 500000` if both are below 100, else 0. -/
@[inline] def f (a b : UInt64) : UInt64 :=
  let x : Option UInt64 := if a < 100 then some a else none
  let y : Option UInt64 := if b < 100 then some b else none
  match x, y with
  | some n, some m => n * 1000 + m + 500000
  | _, _ => 0
```

| | |
|---|---|
| Input | `a = 7`, `b = 3` |
| Lean (`#eval f 7 3`) | `507003` |
| Compiled program in LiteSVM | `500000` |

The compiled program takes the right branch (both values present) and reads 0 for `n` and for `m`. With
`n ≤ m` in the branch instead of the sum, it therefore always answers "yes"; that is how it showed in S👀N,
where the margin comparison accepted an account it should have refused.

What makes it happen, from the variants tried (each built and run the same way):

- Both values must be **named with `let`** before the match. With the two `if`s written directly as the
  subjects of the `match`, the compiled program returns `507003`.
- Both must come out of an `if`. With `let y : Option UInt64 := some b` it returns `507003`.
- One value alone (`let x := if …; match x with …`) is compiled correctly.
- Writing the match as two nested matches, on `x` and then on `y`, does not help: still `500000`.
- It does not matter whether the function is written this way or gets the two values as arguments of an
  `@[inline]` helper that matches on them (which is how it was written in S👀N).

**Workaround we use:** chain the two sides with `Option.bind`, so neither is a named value
(`marginOk?` in `Soon/LimbsMargin.lean`). Here:

```lean
@[inline] def fixed (a b : UInt64) : UInt64 :=
  ((if a < 100 then some a else none : Option UInt64).bind fun n =>
    (if b < 100 then some b else none : Option UInt64).bind fun m => some (n * 1000 + m + 500000)).getD 0
```

`Repro/Bug1.lean` proves `fixed a b = f a b` (`fixed_eq`), and the compiled `fixed` returns `507003`.

## 2. Two additions with carry, one after the other: the second carry is lost

```lean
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
```

| | |
|---|---|
| Input | `a = 0`, `b = 0`, `c = 0` |
| Lean (`#eval f 0 0 0`) | `120` (the second addition is `2^127 + 2^127`, which overflows) |
| Compiled program in LiteSVM | `100` (no overflow reported) |

This is 13 lines without the comments. It did not reproduce when cut further:

- With the carry of the low words left out of `addC`, or with only one of the two comparisons in
  `h1 < a.hi || hi < h1`, the compiled program returns `120`. It needs both.
- With one word in place of the two-word structure it turns into problem 3 (a compile error) or compiles
  correctly, depending on the form.
- One addition alone is compiled correctly; it takes the second, fed from the first one's result.

In S👀N this was the equity sum (`capital + pnl + mark`): the compiled program reported "does not fit" for
0 + 0 + 0.

**A much smaller program that may be the same fault** (a pair that comes out of a branch), in
`Repro/Bug2Small.lean`:

```lean
@[inline] def f (a b c : UInt64) : UInt64 × UInt64 := if a < 10 then (b + c, 1) else (0, 0)
```

with an entry point that does `let r := f a b c` and writes `r.1` and `r.2`.

| | |
|---|---|
| Input | `a = 1`, `b = 2`, `c = 3` |
| Lean (`#eval f 1 2 3`) | `(5, 1)` |
| Compiled program in LiteSVM | `0 0` |

I have not shown that this and the two-addition case are one fault; I only suspect it, because in both a
pair is produced where control flow joins (`||` is a branch).

**Workaround we use:** no pairs. The sum is written on single words with every carry a value of its own
(`equity?` in `Soon/LimbsMargin.lean`). Here:

```lean
@[inline] def fixed (a b c : UInt64) : UInt64 :=
  let l1 := a + b
  let k1 : UInt64 := if l1 < a then 1 else 0
  let l2 := l1 + c
  let k2 : UInt64 := if l2 < l1 then 1 else 0
  let t1 : UInt64 := 0x8000000000000000 + k1
  let t2 := t1 + 0x8000000000000000
  let t3 := t2 + k2
  l2 + (if decide (t2 < t1) || decide (t3 < t2) then 20 else 0) + 100
```

The compiled `fixed` returns `120`. For the small program, an `if` for each part of the pair returns `5 1`.

## 3. A pair whose second part is `x || y`, used twice: lean-svm refuses to compile

```lean
/-- A sum and whether it wrapped. -/
@[inline] def addC (a b : UInt64) : UInt64 × Bool :=
  let s := a + b
  (s, s < a || s < b)

/-- 100 + b + c, + 10 if the first addition wrapped, + 20 if the second did. -/
@[inline] def f (a b c : UInt64) : UInt64 :=
  let s1 := addC a 0x8000000000000000
  let s2 := addC s1.1 0x8000000000000000
  b + c + (if s1.2 then 10 else 0) + (if s2.2 then 20 else 0) + 100
```

| | |
|---|---|
| Input | none: it does not compile |
| Lean (`#eval f 0 0 0`) | `120` |
| lean-svm | `compile error (Repro.Bug3.entrypoint): expected scalar value for register, got: LeanSVM.Compiler.Val.structVal #[LeanSVM.Compiler.Val.reg 74, LeanSVM.Compiler.Val.reg 77]` |

This one is not a wrong program: nothing is produced. With one comparison in place of `s < a || s < b` the
same program compiles and returns `120`, so it is the `||` inside the pair, with the pair used a second
time. The two-word `addC` of problem 2 gives the same error when it is called as `addC ⟨0, a⟩ ⟨0, b⟩` and
then `addC s1.1 ⟨0, c⟩`; called as in problem 2 it compiles, to the wrong program.

**Workaround we use:** the same as for 2, no pair: each carry is its own `let`.

## What this means for S👀N

A theorem about a Lean function says nothing about what lean-svm makes of it. All three functions above are
ordinary Lean, and the first two were proven correct in S👀N before the compiled program was found to
disagree. Only the comparison with Rust in LiteSVM (`scripts/limbs-test.sh`) showed it. `lsk prove` was not
run on these programs.

## Output of `scripts/lean-svm-bugs.sh`, 2026-12-15

```
=== Repro/Bug1.lean: what Lean computes
info: Repro/Bug1.lean:15:0: 507003
=== Repro/Bug2.lean: what Lean computes
info: Repro/Bug2.lean:25:0: 120
info: Repro/Bug2.lean:38:0: 120
=== Repro/Bug2Small.lean: what Lean computes
info: Repro/Bug2Small.lean:10:0: (5, 1)
=== Repro/Bug3.lean: what Lean computes
info: Repro/Bug3.lean:18:0: 120
info: Repro/Bug3.lean:28:0: 120
--- Repro.Bug1.entrypoint, instruction data: 7 3
compiled program: 500000 0
--- Repro.Bug1.entryFixed, instruction data: 7 3
compiled program: 507003 0
--- Repro.Bug2.entrypoint, instruction data: 0 0 0
compiled program: 100 0
--- Repro.Bug2.entryFixed, instruction data: 0 0 0
compiled program: 120 0
--- Repro.Bug2Small.entrypoint, instruction data: 1 2 3
compiled program: 0 0
--- Repro.Bug2Small.entryFixed, instruction data: 1 2 3
compiled program: 5 1
--- Repro.Bug3.entrypoint, instruction data: 0 0 0
compile error (Repro.Bug3.entrypoint): expected scalar value for register, got: LeanSVM.Compiler.Val.structVal #[LeanSVM.Compiler.Val.reg 74, LeanSVM.Compiler.Val.reg 77]
--- Repro.Bug3.entryFixed, instruction data: 0 0 0
compiled program: 120 0
```
