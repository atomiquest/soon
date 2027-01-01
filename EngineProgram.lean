import Kit
import Soon.EngineLimbs
import Soon.Table

/-!
# S👀N engine (on-chain): the engine's state for one market, and adding accounts to it

The first part of roadmap issue #3. This program holds the risk engine of `Soon/EngineLimbs.lean` (the one on
two-word values) in the bytes of one account per market. So far it creates that state and adds accounts to it.
There are no deposits, withdrawals, trades or liquidations yet, and no tokens: every balance it writes is zero.

It is a program of its own, next to `Program.lean` (the market and its status), for two reasons. `Program.lean`
has room for one more 32-byte key comparison before the bytecode prover can no longer follow it, and this needs
three. And any change there means running that prover again. The two programs meet in one place: an engine
belongs to a market, whose account the instructions here read and never write.

## The state account

Owned by this program, exactly 6272 bytes: a header of 128 bytes and a fixed slab of 64 slots of 96 bytes, as in
Percolator. Each number is a u64, little-endian; a 128-bit value is two of them, the low word first.

    0..8     status: 0 uninitialized, 1 an engine
    8..40    the market's address
    40..72   the program that owned the market's account when the engine was made
    72..88   the vault                                    (`LEngine.vault`)
    88..104  insurance                                    (`LEngine.insurance`)
    104..120 losses written off                           (`LEngine.lossAccum`)
    120..128 how many slots are used
    128..    the slots; slot `i` starts at 128 + 96 × i:
      0..32  the address of who owns the account
      32..40 what it is: 0 a user, 1 an LP
      40..56 capital                                      (`LAccount.capital`)
      56..72 realized PnL, two's complement               (`LAccount.pnl`)
      72..88 position, two's complement                   (`LAccount.pos`)
      88..96 the index the position was last settled at   (`LAccount.entry`)

`decode` reads these bytes as an `LEngine`; the theorems say what each instruction does to it.

## Instructions

Accounts, always these three: 0 the engine's state (writable); 1 the market; 2 who signs.
Instruction data: one u64, little-endian, and nothing after it.

    tag 0  init      make an uninitialized account the engine of a live market. The signer must be the authority
                     the market stores. The engine starts empty.
    tag 1  add user  give the signer a new account in the next free slot, with everything in it zero
    tag 2  add LP    the same, marked as an LP

Adding an account is refused once the market is no longer live, and when all 64 slots are used.

## What is from Percolator, and what differs

The slab, the two kinds of account and the empty new account are Percolator's (`materialize_at` and
`empty_account` in `src/percolator.rs` at its commit 1dc4466, the last shape with a slab; it has since moved to
one account per trader). Differences:

- Percolator keeps a free list and a bitmap, because it frees slots. Nothing here frees one yet, so the used slots
  are the first `count`, and a new account takes slot `count`.
- Percolator's engine leaves who may add an account to the program around it, and that program charges for it (a
  minimum deposit). Here anyone who signs may add one, for nothing, as there are no tokens yet: **one person can
  fill all 64 slots.** Deposits have to close that before this is deployed anywhere.
-/

namespace EngineProgram

open LeanSVM Kit
open Soon Soon.Limbs Soon.Fixed

/-! ## The program -/

/-- Make `engine` the engine of `market`. Every byte of the header is written, so nothing is assumed about what
was there; a slot is written whole when it is given out. -/
@[inline] def init (engine market who : AccountView) : SolanaM Unit := do
  let st ← AccountView.readDataU64 engine 0
  SolanaM.require (st == 0) Err.accountAlreadyInitialized
  requireKey who (market + 88) Err.missingRequiredSignature
  let k0 ← rawLoadU64 (market + 8)
  let k1 ← rawLoadU64 (market + 16)
  let k2 ← rawLoadU64 (market + 24)
  let k3 ← rawLoadU64 (market + 32)
  let o0 ← rawLoadU64 (market + 40)
  let o1 ← rawLoadU64 (market + 48)
  let o2 ← rawLoadU64 (market + 56)
  let o3 ← rawLoadU64 (market + 64)
  rawStoreU64 (engine + 88) 1
  rawStoreU64 (engine + 96) k0
  rawStoreU64 (engine + 104) k1
  rawStoreU64 (engine + 112) k2
  rawStoreU64 (engine + 120) k3
  rawStoreU64 (engine + 128) o0
  rawStoreU64 (engine + 136) o1
  rawStoreU64 (engine + 144) o2
  rawStoreU64 (engine + 152) o3
  rawStoreU64 (engine + 160) 0
  rawStoreU64 (engine + 168) 0
  rawStoreU64 (engine + 176) 0
  rawStoreU64 (engine + 184) 0
  rawStoreU64 (engine + 192) 0
  rawStoreU64 (engine + 200) 0
  rawStoreU64 (engine + 208) 0

/-- Give `who` slot `count`, with `kind` and zeros, and count it. -/
@[inline] def add (engine market who : AccountView) (kind : UInt64) : SolanaM Unit := do
  let st ← AccountView.readDataU64 engine 0
  SolanaM.require (st == 1) Err.uninitializedAccount
  requireKey market (engine + 96) Err.invalidAccountData
  let n ← rawLoadU64 (engine + 208)
  SolanaM.require (n < 64) Err.maxAccountsDataAlloc
  let w0 ← rawLoadU64 (who + 8)
  let w1 ← rawLoadU64 (who + 16)
  let w2 ← rawLoadU64 (who + 24)
  let w3 ← rawLoadU64 (who + 32)
  let slot := engine + (216 + 96 * n)
  rawStoreU64 slot w0
  rawStoreU64 (slot + 8) w1
  rawStoreU64 (slot + 16) w2
  rawStoreU64 (slot + 24) w3
  rawStoreU64 (slot + 32) kind
  rawStoreU64 (slot + 40) 0
  rawStoreU64 (slot + 48) 0
  rawStoreU64 (slot + 56) 0
  rawStoreU64 (slot + 64) 0
  rawStoreU64 (slot + 72) 0
  rawStoreU64 (slot + 80) 0
  rawStoreU64 (slot + 88) 0
  rawStoreU64 (engine + 208) (n + 1)

/-- What every instruction checks first: the signature; that the engine's account is writable, this program's and
6272 bytes; that the market's is 80 bytes and live. -/
@[inline] def checks (engine market who : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner who
  requireWritable engine
  requireOwner engine progId Err.illegalOwner
  let len ← AccountView.dataLen engine
  SolanaM.require (len == 6272) Err.invalidAccountData
  let mlen ← AccountView.dataLen market
  SolanaM.require (mlen == 80) Err.invalidAccountData
  let mst ← AccountView.readDataU64 market 72
  SolanaM.require (mst == 1) Err.invalidAccountData

/-- The three instructions, once the accounts and the tag are read. -/
@[inline] def run (engine market who : AccountView) (progId : Ptr) (tag : UInt64) : SolanaM Unit := do
  checks engine market who progId
  if tag == 0 then init engine market who
  else do
    SolanaM.require (tag < 3) Err.invalidInstructionData
    add engine market who (tag - 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (engine, market, who, ix, progId) ← Input.parseStrict3 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let tag ← loadU64 ix.ptr 0
  run engine market who progId tag

/-! ## Reading the bytes as the engine -/

/-- Two words, the low one first. -/
def word2 (s : SvmState) (p : Ptr) : W128 := ⟨s.readU64 p, s.readU64 (p + 8)⟩

/-- Where slot `i` starts. -/
def slotPtr (engine : Ptr) (i : Nat) : Ptr := engine + UInt64.ofNat (216 + 96 * i)

/-- The engine account held in the slot at `p`. -/
def slotAccount (s : SvmState) (p : Ptr) : LAccount :=
  { capital := word2 s (p + 40), pnl := S128.ofBits (word2 s (p + 56)), pos := S128.ofBits (word2 s (p + 72)),
    entry := s.readU64 (p + 88) }

def status (s : SvmState) (engine : Ptr) : UInt64 := s.readU64 (engine + 88)
def count (s : SvmState) (engine : Ptr) : UInt64 := s.readU64 (engine + 208)

/-- **The engine an account's bytes stand for**: the three totals, and the first `count` slots. -/
def decode (s : SvmState) (engine : Ptr) : LEngine :=
  { vault := word2 s (engine + 160), insurance := word2 s (engine + 176), lossAccum := word2 s (engine + 192),
    accounts := (List.range (count s engine).toNat).map (fun i => slotAccount s (slotPtr engine i)) }

/-- An account with nothing in it. -/
def emptyAccount : LAccount := ⟨⟨0, 0⟩, S128.ofBits ⟨0, 0⟩, S128.ofBits ⟨0, 0⟩, 0⟩

/-! ## Writing words in a row -/

/-- Write words one after another from `p`. -/
def writeRow (s : SvmState) (p : Ptr) : List UInt64 → SvmState
  | [] => s
  | v :: vs => writeRow (s.writeU64 p v) (p + 8) vs

theorem next_toNat {p : Ptr} {n : Nat} (h : p.toNat + 8 * (n + 1) < 2 ^ 64) : (p + 8).toNat = p.toNat + 8 := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- A row leaves every word outside it as it was. -/
theorem writeRow_out : ∀ (vs : List UInt64) (s : SvmState) (p q : Ptr), p.toNat + 8 * vs.length < 2 ^ 64 →
    q.toNat + 8 < 2 ^ 64 → (q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 * vs.length ≤ q.toNat) →
    (writeRow s p vs).readU64 q = s.readU64 q
  | [], _, _, _, _, _, _ => rfl
  | v :: vs, s, p, q, hp, hq, h => by
    simp only [List.length_cons] at hp h
    have hn := next_toNat hp
    show (writeRow (s.writeU64 p v) (p + 8) vs).readU64 q = _
    rw [writeRow_out vs _ (p + 8) q (by omega) hq (by omega)]
    have c : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 0xFFFFFFFFFFFFFFF7 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    apply readU64_writeU64_disjoint
    · rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, hn, UInt64.toNat_add, e8, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [UInt64.le_iff_toNat_le, c]; omega
    · rw [UInt64.le_iff_toNat_le, c]; omega

/-- Word `i` of a row reads back as it was written. -/
theorem writeRow_in : ∀ (vs : List UInt64) (s : SvmState) (p : Ptr) (i : Nat) (v : UInt64),
    p.toNat + 8 * vs.length < 2 ^ 64 → vs[i]? = some v →
    (writeRow s p vs).readU64 (p + UInt64.ofNat (8 * i)) = v
  | [], _, _, _, _, _, h => by simp at h
  | w :: vs, s, p, 0, v, hp, h => by
    simp only [List.length_cons] at hp
    have hn := next_toNat hp
    simp at h; subst h
    show (writeRow (s.writeU64 p w) (p + 8) vs).readU64 (p + 0) = w
    rw [UInt64.add_zero, writeRow_out vs _ (p + 8) p (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same _ _ _
  | w :: vs, s, p, i + 1, v, hp, h => by
    simp only [List.length_cons] at hp
    have hn := next_toNat hp
    have ih := writeRow_in vs (s.writeU64 p w) (p + 8) i v (by omega) (by simpa using h)
    have e : p + UInt64.ofNat (8 * (i + 1)) = p + 8 + UInt64.ofNat (8 * i) := by
      rw [UInt64.add_assoc]; congr 1
      rw [Nat.mul_add, Nat.add_comm, UInt64.ofNat_add]; rfl
    rw [e]; exact ih

/-! ## What each instruction does

Each theorem assumes one thing about the input: that the loader did not put the engine's account so close to the
end of memory that its 88 bytes of header and 6272 bytes of data wrap around. -/

/-- The engine's account does not wrap past the end of memory. -/
def Fits (engine : Ptr) : Prop := engine.toNat + 6368 < 2 ^ 64

theorem at_toNat {e : Ptr} {k : UInt64} (hf : Fits e) (hk : k.toNat ≤ 6360) : (e + k).toNat = e.toNat + k.toNat := by
  unfold Fits at hf; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

theorem slotPtr_toNat {e : Ptr} {i : Nat} (hf : Fits e) (hi : i < 64) :
    (slotPtr e i).toNat = e.toNat + 216 + 96 * i := by
  have h : (UInt64.ofNat (216 + 96 * i)).toNat = 216 + 96 * i := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold slotPtr; rw [at_toNat hf (by omega), h]; omega

/-- A slot's account reads the same in two states that agree on the slot's words. -/
theorem slotAccount_congr {s s' : SvmState} {p : Ptr}
    (h : ∀ j, j < 12 → s'.readU64 (p + UInt64.ofNat (8 * j)) = s.readU64 (p + UInt64.ofNat (8 * j))) :
    slotAccount s' p = slotAccount s p := by
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  have h9 := h 9 (by decide); have h10 := h 10 (by decide); have h11 := h 11 (by decide)
  have e6 : p + 40 + 8 = p + 48 := by rw [UInt64.add_assoc]; rfl
  have e8 : p + 56 + 8 = p + 64 := by rw [UInt64.add_assoc]; rfl
  have e10 : p + 72 + 8 = p + 80 := by rw [UInt64.add_assoc]; rfl
  unfold slotAccount word2
  rw [e6, e8, e10]
  rw [show s'.readU64 (p + 40) = s.readU64 (p + 40) from h5, show s'.readU64 (p + 48) = s.readU64 (p + 48) from h6,
    show s'.readU64 (p + 56) = s.readU64 (p + 56) from h7, show s'.readU64 (p + 64) = s.readU64 (p + 64) from h8,
    show s'.readU64 (p + 72) = s.readU64 (p + 72) from h9, show s'.readU64 (p + 80) = s.readU64 (p + 80) from h10,
    show s'.readU64 (p + 88) = s.readU64 (p + 88) from h11]

/-- **What every instruction has checked when it succeeds**: the third account signed; the engine's account is
writable, this program's and 6272 bytes; the market's is 80 bytes with the status word of a live market. Nothing
has changed yet. -/
theorem checks_ok {engine market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checks engine market who progId s = .ok u s') :
    s.readU8 (who + 1) ≠ 0 ∧ s.readU8 (engine + 2) ≠ 0 ∧ key s (engine + 40) = key s progId ∧
    s.readU64 (engine + 80) = 6272 ∧ s.readU64 (market + 80) = 80 ∧ s.readU64 (market + 160) = 1 ∧ s' = s := by
  unfold checks at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hml, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hst, hs⟩ := require_ok h
  have e : market + (ABI.accDataOffset + 72) = market + 160 := rfl
  rw [e] at hst
  exact ⟨hsig, hw, hown, by simpa using hlen, by simpa using hml, by simpa using hst, hs⟩

/-- **What `init` does.** When it succeeds: the status word was zero and the signer is the authority the market
stores. Afterwards the account is an engine, it stores the market's address and the program that owns the market,
and it reads as an engine with nothing in it: no vault, no insurance, no losses, no accounts. -/
theorem init_ok {engine market who : AccountView} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : init engine market who s = .ok u s') :
    status s engine = 0 ∧ key s (who + 8) = key s (market + 88) ∧
    status s' engine = 1 ∧ key s' (engine + 96) = key s (market + 8) ∧ key s' (engine + 128) = key s (market + 40) ∧
    decode s' engine = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, []⟩ := by
  unfold init at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have hb : (engine + 88).toNat = engine.toNat + 88 := at_toNat hf (by decide)
  have hlt : (engine + 88).toNat + 8 * 16 < 2 ^ 64 := by unfold Fits at hf; omega
  have row : s' = writeRow s (engine + 88) [1, s.readU64 (market + 8), s.readU64 (market + 16),
      s.readU64 (market + 24), s.readU64 (market + 32), s.readU64 (market + 40), s.readU64 (market + 48),
      s.readU64 (market + 56), s.readU64 (market + 64), 0, 0, 0, 0, 0, 0, 0] := by
    simp only [rawStoreU64, bind_apply] at h
    cases h
    simp only [writeRow, UInt64.add_assoc, UInt64.reduceAdd]
  have rd : ∀ (i : Nat) (v : UInt64), ([1, s.readU64 (market + 8), s.readU64 (market + 16),
      s.readU64 (market + 24), s.readU64 (market + 32), s.readU64 (market + 40), s.readU64 (market + 48),
      s.readU64 (market + 56), s.readU64 (market + 64), 0, 0, 0, 0, 0, 0, 0] : List UInt64)[i]? = some v →
      s'.readU64 (engine + (88 + UInt64.ofNat (8 * i))) = v := by
    intro i v hv
    rw [row, ← UInt64.add_assoc]; exact writeRow_in _ s (engine + 88) i v hlt hv
  have r0 : s'.readU64 (engine + 88) = 1 := rd 0 _ rfl
  have r15 : s'.readU64 (engine + 208) = 0 := rd 15 _ rfl
  refine ⟨by simpa [status] using hst, hkey, r0, ?_, ?_, ?_⟩
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 1 _ rfl) (Prod.ext (rd 2 _ rfl) (Prod.ext (rd 3 _ rfl) (rd 4 _ rfl)))
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 5 _ rfl) (Prod.ext (rd 6 _ rfl) (Prod.ext (rd 7 _ rfl) (rd 8 _ rfl)))
  · unfold decode count word2
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r15, show s'.readU64 (engine + 160) = 0 from rd 9 _ rfl, show s'.readU64 (engine + 168) = 0 from rd 10 _ rfl,
      show s'.readU64 (engine + 176) = 0 from rd 11 _ rfl, show s'.readU64 (engine + 184) = 0 from rd 12 _ rfl,
      show s'.readU64 (engine + 192) = 0 from rd 13 _ rfl, show s'.readU64 (engine + 200) = 0 from rd 14 _ rfl]
    rfl

/-- **What adding an account does.** When it succeeds: the account was an engine, the second account is the market
it belongs to, and fewer than 64 slots were used. Afterwards it reads as the same engine with one empty account
added at the end, and nothing else about it has changed: the same vault, insurance and losses, the same accounts
before it, the same market. The new slot stores the signer's address and the kind, and the owner and kind of every
slot before it are as they were. -/
theorem add_ok {engine market who : AccountView} {kind : UInt64} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : add engine market who kind s = .ok u s') :
    status s engine = 1 ∧ key s (market + 8) = key s (engine + 96) ∧ (count s engine).toNat < 64 ∧
    decode s' engine = { decode s engine with accounts := (decode s engine).accounts ++ [emptyAccount] } ∧
    (count s' engine).toNat = (count s engine).toNat + 1 ∧
    key s' (slotPtr engine (count s engine).toNat) = key s (who + 8) ∧
    s'.readU64 (slotPtr engine (count s engine).toNat + 32) = kind ∧
    status s' engine = 1 ∧ key s' (engine + 96) = key s (engine + 96) ∧ key s' (engine + 128) = key s (engine + 128) ∧
    (∀ i, i < (count s engine).toNat → key s' (slotPtr engine i) = key s (slotPtr engine i) ∧
      s'.readU64 (slotPtr engine i + 32) = s.readU64 (slotPtr engine i + 32)) := by
  unfold add at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have hst' : status s engine = 1 := by simpa [status] using hst
  have hc : s.readU64 (engine + 208) = count s engine := rfl
  rw [hc] at h hn
  generalize hN : count s engine = n at h hn ⊢
  have hlt : n.toNat < 64 := by
    have := of_decide_eq_true hn
    rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have h216 : (216 : UInt64).toNat = 216 := rfl
  have hoff : 216 + 96 * n = UInt64.ofNat (216 + 96 * n.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_add, UInt64.toNat_mul, h96, h216]; omega
  rw [hoff] at h
  have hslot := slotPtr_toNat hf hlt
  change _ = _ at h
  have hp : engine + UInt64.ofNat (216 + 96 * n.toNat) = slotPtr engine n.toNat := rfl
  rw [hp] at h
  generalize slotPtr engine n.toNat = p at h hslot ⊢
  unfold Fits at hf
  have hplt : p.toNat + 8 * 12 < 2 ^ 64 := by omega
  have h208 : (engine + 208).toNat = engine.toNat + 208 := at_toNat hf (by decide)
  let row : List UInt64 := [s.readU64 (who + 8), s.readU64 (who + 16), s.readU64 (who + 24), s.readU64 (who + 32),
    kind, 0, 0, 0, 0, 0, 0, 0]
  have hs' : s' = writeRow (writeRow s p row) (engine + 208) [n + 1] := by
    simp only [rawStoreU64, bind_apply] at h
    cases h
    simp only [row, writeRow, UInt64.add_assoc, UInt64.reduceAdd]
  -- a word of the new slot
  have rin : ∀ (i : Nat) (v : UInt64), i < 12 → row[i]? = some v → s'.readU64 (p + UInt64.ofNat (8 * i)) = v := by
    intro i v hi hv
    have hq : (p + UInt64.ofNat (8 * i)).toNat = p.toNat + 8 * i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    rw [hs', writeRow_out [n + 1] _ _ _ (by rw [h208]; simp; omega) (by omega) (by rw [h208, hq]; simp; omega)]
    exact writeRow_in row s p i v hplt hv
  -- a word outside the new slot and not the count
  have rout : ∀ q : Ptr, q.toNat + 8 ≤ p.toNat → (q.toNat + 8 ≤ engine.toNat + 208 ∨ engine.toNat + 216 ≤ q.toNat) →
      s'.readU64 q = s.readU64 q := by
    intro q h1 h2
    rw [hs', writeRow_out [n + 1] _ _ _ (by rw [h208]; simp; omega) (by omega) (by rw [h208]; simp; omega)]
    exact writeRow_out row s p q hplt (by omega) (Or.inl h1)
  -- a word of the header before the count
  have rhd : ∀ k : UInt64, k.toNat ≤ 200 → s'.readU64 (engine + k) = s.readU64 (engine + k) := by
    intro k hk
    have := at_toNat (e := engine) (k := k) hf (by omega)
    exact rout _ (by omega) (by omega)
  have rcount : s'.readU64 (engine + 208) = n + 1 := by
    have := writeRow_in [n + 1] (writeRow s p row) (engine + 208) 0 (n + 1) (by rw [h208]; simp; omega) rfl
    rw [hs']; simpa using this
  have hcount : (count s' engine).toNat = n.toNat + 1 := by
    unfold count; rw [rcount, UInt64.toNat_add]
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  -- a word of an earlier slot
  have rold : ∀ i, i < n.toNat → ∀ j, j < 12 →
      s'.readU64 (slotPtr engine i + UInt64.ofNat (8 * j)) = s.readU64 (slotPtr engine i + UInt64.ofNat (8 * j)) := by
    intro i hi j hj
    have h1 := slotPtr_toNat (e := engine) hf (show i < 64 by omega)
    have h2 : (slotPtr engine i + UInt64.ofNat (8 * j)).toNat = engine.toNat + 216 + 96 * i + 8 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', h1]; omega
    exact rout _ (by omega) (by omega)
  have hkey' : ∀ k : UInt64, k.toNat ≤ 176 → key s' (engine + k) = key s (engine + k) := by
    intro k hk
    have t8 : (8 : UInt64).toNat = 8 := rfl
    have t16 : (16 : UInt64).toNat = 16 := rfl
    have t24 : (24 : UInt64).toNat = 24 := rfl
    unfold key
    rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, rhd k (by omega),
      rhd (k + 8) (by rw [UInt64.toNat_add]; omega), rhd (k + 16) (by rw [UInt64.toNat_add]; omega),
      rhd (k + 24) (by rw [UInt64.toNat_add]; omega)]
  refine ⟨hst', hkey, hlt, ?_, hcount, ?_, rin 4 kind (by decide) rfl, ?_, hkey' 96 (by decide), hkey' 128 (by decide), ?_⟩
  · unfold decode
    rw [hcount, hN, List.range_succ, List.map_append]
    have w160 : word2 s' (engine + 160) = word2 s (engine + 160) := by
      unfold word2; rw [UInt64.add_assoc, rhd 160 (by decide), rhd (160 + 8) (by decide)]
    have w176 : word2 s' (engine + 176) = word2 s (engine + 176) := by
      unfold word2; rw [UInt64.add_assoc, rhd 176 (by decide), rhd (176 + 8) (by decide)]
    have w192 : word2 s' (engine + 192) = word2 s (engine + 192) := by
      unfold word2; rw [UInt64.add_assoc, rhd 192 (by decide), rhd (192 + 8) (by decide)]
    have hmap : (List.range n.toNat).map (fun i => slotAccount s' (slotPtr engine i))
        = (List.range n.toNat).map (fun i => slotAccount s (slotPtr engine i)) := by
      apply List.map_congr_left
      intro i hi
      exact slotAccount_congr (rold i (List.mem_range.mp hi))
    have hnew : slotAccount s' (slotPtr engine n.toNat) = emptyAccount := by
      have hpe : slotPtr engine n.toNat = p := by
        apply UInt64.toNat_inj.mp; rw [slotPtr_toNat hf hlt, hslot]
      rw [hpe]
      unfold slotAccount word2 emptyAccount
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [show s'.readU64 (p + 40) = 0 from rin 5 _ (by decide) rfl, show s'.readU64 (p + 48) = 0 from rin 6 _ (by decide) rfl,
        show s'.readU64 (p + 56) = 0 from rin 7 _ (by decide) rfl, show s'.readU64 (p + 64) = 0 from rin 8 _ (by decide) rfl,
        show s'.readU64 (p + 72) = 0 from rin 9 _ (by decide) rfl, show s'.readU64 (p + 80) = 0 from rin 10 _ (by decide) rfl,
        show s'.readU64 (p + 88) = 0 from rin 11 _ (by decide) rfl]
    rw [w160, w176, w192, hmap]
    simp only [List.map_cons, List.map_nil, hnew]
  · have r0 := rin 0 _ (by decide) rfl
    have e0 : p + UInt64.ofNat (8 * 0) = p := UInt64.add_zero p
    rw [e0] at r0
    unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext r0 (Prod.ext (rin 1 _ (by decide) rfl) (Prod.ext (rin 2 _ (by decide) rfl) (rin 3 _ (by decide) rfl)))
  · unfold status; rw [rhd 88 (by decide)]; exact hst'
  · intro i hi
    have r := rold i hi
    have r0 := r 0 (by decide)
    have e0 : slotPtr engine i + UInt64.ofNat (8 * 0) = slotPtr engine i := UInt64.add_zero _
    rw [e0] at r0
    exact ⟨Prod.ext r0 (Prod.ext (r 1 (by decide)) (Prod.ext (r 2 (by decide)) (r 3 (by decide)))), r 4 (by decide)⟩

/-! ## The same, as the unbounded engine of `Soon/Engine.lean` -/

/-- The unbounded engine an account's bytes stand for. -/
def model (s : SvmState) (engine : Ptr) : Engine := (decode s engine).fix.abs

theorem emptyAccount_abs : emptyAccount.fix.abs = ⟨0, 0, 0, 0⟩ := by decide +kernel

/-- **A new engine's books balance**, at every index: it holds nothing and owes nothing. -/
theorem init_inv {engine market who : AccountView} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : init engine market who s = .ok u s') (o : Nat) : Soon.Inv o (model s' engine) := by
  obtain ⟨_, _, _, _, _, hd⟩ := init_ok hf h
  unfold model; rw [hd]
  have hz : (⟨0, 0⟩ : W128).toNat = 0 := by decide
  simp [Soon.Inv, FEngine.abs, LEngine.fix, sumOf, hz]

/-- **Adding an account on chain is `Soon.Table.addAccount` with nothing in it**: the operation the game uses to
seat a player. -/
theorem add_model {engine market who : AccountView} {kind : UInt64} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : add engine market who kind s = .ok u s') : model s' engine = Table.addAccount (model s engine) 0 := by
  obtain ⟨_, _, _, hd, _⟩ := add_ok hf h
  unfold model; rw [hd]
  simp [Table.addAccount, FEngine.abs, LEngine.fix, emptyAccount_abs]

/-- **Adding an account keeps the engine's books balanced**, at every index. -/
theorem add_inv {engine market who : AccountView} {kind : UInt64} {s s' : SvmState} {u : Unit} {o : Nat}
    (hf : Fits engine) (h : add engine market who kind s = .ok u s') (hi : Soon.Inv o (model s engine)) :
    Inv o (model s' engine) := by
  rw [add_model hf h]; exact Table.addAccount_inv 0 hi

/-- **What a successful instruction was.** `run` is everything the program does once it has read its accounts and
the tag. When it succeeds, `checks_ok` held, and it was `init` (tag 0), or an account was added, a user (tag 1) or
an LP (tag 2). No other tag succeeds. -/
theorem run_ok {engine market who : AccountView} {progId : Ptr} {tag : UInt64} {s s' : SvmState} {u : Unit}
    (h : run engine market who progId tag s = .ok u s') :
    checks engine market who progId s = .ok () s ∧
    ((tag = 0 ∧ init engine market who s = .ok () s') ∨ (tag = 1 ∧ add engine market who 0 s = .ok () s') ∨
      (tag = 2 ∧ add engine market who 1 s = .ok () s')) := by
  unfold run at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hs := (checks_ok h1).2.2.2.2.2.2
  rw [hs] at h h1
  refine ⟨h1, ?_⟩
  by_cases h0 : tag = 0
  · subst h0; exact Or.inl ⟨rfl, by simpa using h⟩
  · have hb : (tag == 0) = false := by simpa using h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨hlt, hs2⟩ := require_ok h2
    rw [hs2] at h
    have hlt' := of_decide_eq_true hlt
    rw [UInt64.lt_iff_toNat_lt] at hlt'
    have h3 : (3 : UInt64).toNat = 3 := rfl
    have hne : tag.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by rw [e]; rfl))
    rcases (show tag.toNat = 1 ∨ tag.toNat = 2 by omega) with e | e
    · have : tag = 1 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst this; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · have : tag = 2 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst this; exact Or.inr (Or.inr ⟨rfl, h⟩)

end EngineProgram
