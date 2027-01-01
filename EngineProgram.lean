import Kit
import Soon.EngineLimbs
import Soon.Table

/-!
# S👀N engine (on-chain): the engine's state for one market, and one account per trader

The first part of roadmap issue #3. This program holds the risk engine of `Soon/EngineLimbs.lean` (the one on
two-word values) in account data: one account for what the engine has in total, and one for each trader. So far it
creates both. There are no deposits, withdrawals, trades or liquidations yet, and no tokens: every balance it
writes is zero.

It is a program of its own, next to `Program.lean` (the market and its status), for two reasons. `Program.lean`
has room for one more 32-byte key comparison before the bytecode prover can no longer follow it, and this needs
five. And any change there means running that prover again. The two programs meet in one place: an engine belongs
to a market, whose account the instructions here read and never write.

## The two kinds of account

Both are owned by this program and exactly 128 bytes. Each number is a u64, little-endian; a 128-bit value is two
of them, the low word first. The first word says which kind it is, so one can never be taken for the other.

The engine, one per market:

    0..8     1
    8..40    the market's address
    40..72   the program that owned the market's account when the engine was made
    72..88   the vault                                    (`LEngine.vault`)
    88..104  insurance                                    (`LEngine.insurance`)
    104..120 losses written off                           (`LEngine.lossAccum`)
    120..128 how many traders' accounts it has

A trader's account, as many as there are traders:

    0..8     2 a user, 3 an LP
    8..40    the address of the engine it belongs to
    40..72   the address of who owns it
    72..88   capital                                      (`LAccount.capital`)
    88..104  realized PnL, two's complement               (`LAccount.pnl`)
    104..120 position, two's complement                   (`LAccount.pos`)
    120..128 the index the position was last settled at   (`LAccount.entry`)

A first word of 0 is an account that was only allocated.

`engineOf` reads the engine's account, with a list of traders' accounts, as an `LEngine`. No transaction holds
every trader's account, so the theorems are about the accounts that are in it, for **any** list of the others.

## Instructions

Instruction data: one u64, little-endian, and nothing after it.

    tag 0  init      accounts: 0 the engine (writable), 1 the market, 2 who signs. Make an uninitialized account the
                     engine of a live market. The signer must be the authority the market stores. It starts empty.
    tag 1  add user  accounts: 0 the engine (writable), 1 the market, 2 the trader's account (writable), 3 who signs.
                     Make an uninitialized account the signer's account with this engine, with everything in it
                     zero, and count it.
    tag 2  add LP    the same, marked as an LP

Adding an account is refused once the market is no longer live.

## What is from Percolator, and what differs

One account per trader that names its market and its owner, started empty, with a checked count of them on the
market's side, is Percolator's (`PortfolioAccountV16Account::init_empty_in_place` and
`register_empty_materialized_portfolio_not_atomic` in `src/v16.rs` at its commit afdadec). Differences:

- Percolator's account also stores its own address and a layout version. Here the address is the account's own, and
  the first word and the size say what the layout is.
- Percolator has no kind on the account; its earlier versions did (0 a user, 1 an LP), and issue #3 asks for it.
- Percolator also takes accounts away again and lowers the count. Nothing here closes one yet.
-/

namespace EngineProgram

open LeanSVM Kit
open Soon Soon.Limbs Soon.Fixed

/-! ## The program -/

/-- What every instruction checks of the engine, the market and the signer: the signature; that the engine's account
is writable, this program's and 128 bytes; that the market's is 80 bytes and live. -/
@[inline] def checks (engine market who : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner who
  requireWritable engine
  requireOwner engine progId Err.illegalOwner
  let len ← AccountView.dataLen engine
  SolanaM.require (len == 128) Err.invalidAccountData
  let mlen ← AccountView.dataLen market
  SolanaM.require (mlen == 80) Err.invalidAccountData
  let mst ← rawLoadU64 (market + 160)
  SolanaM.require (mst == 1) Err.invalidAccountData

/-- Make `engine` the engine of `market`. Every byte is written, so nothing is assumed about what was there but
the first word. -/
@[inline] def init (engine market who : AccountView) (progId : Ptr) : SolanaM Unit := do
  checks engine market who progId
  let st ← rawLoadU64 (engine + 88)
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

/-- Make `trader` the account of `who` with `engine`, of the given kind (2 a user, 3 an LP), with zeros in it, and
count it. Every byte of the trader's account is written. -/
@[inline] def add (engine market trader who : AccountView) (progId : Ptr) (kind : UInt64) : SolanaM Unit := do
  checks engine market who progId
  let st ← rawLoadU64 (engine + 88)
  SolanaM.require (st == 1) Err.uninitializedAccount
  requireKey market (engine + 96) Err.invalidAccountData
  requireWritable trader
  requireOwner trader progId Err.illegalOwner
  let tlen ← AccountView.dataLen trader
  SolanaM.require (tlen == 128) Err.invalidAccountData
  let tst ← rawLoadU64 (trader + 88)
  SolanaM.require (tst == 0) Err.accountAlreadyInitialized
  let n ← rawLoadU64 (engine + 208)
  SolanaM.require (n < 0xFFFFFFFFFFFFFFFF) Err.arithmeticOverflow
  let e0 ← rawLoadU64 (engine + 8)
  let e1 ← rawLoadU64 (engine + 16)
  let e2 ← rawLoadU64 (engine + 24)
  let e3 ← rawLoadU64 (engine + 32)
  let w0 ← rawLoadU64 (who + 8)
  let w1 ← rawLoadU64 (who + 16)
  let w2 ← rawLoadU64 (who + 24)
  let w3 ← rawLoadU64 (who + 32)
  rawStoreU64 (trader + 88) kind
  rawStoreU64 (trader + 96) e0
  rawStoreU64 (trader + 104) e1
  rawStoreU64 (trader + 112) e2
  rawStoreU64 (trader + 120) e3
  rawStoreU64 (trader + 128) w0
  rawStoreU64 (trader + 136) w1
  rawStoreU64 (trader + 144) w2
  rawStoreU64 (trader + 152) w3
  rawStoreU64 (trader + 160) 0
  rawStoreU64 (trader + 168) 0
  rawStoreU64 (trader + 176) 0
  rawStoreU64 (trader + 184) 0
  rawStoreU64 (trader + 192) 0
  rawStoreU64 (trader + 200) 0
  rawStoreU64 (trader + 208) 0
  rawStoreU64 (engine + 208) (n + 1)

/-- Three accounts: `init`, and only tag 0. Any other number: adding an account, tag 1 or 2, which needs four. No
account may be given twice. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 3 then do
    let (engine, market, who, ix, progId) ← Input.parseStrict3 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let tag ← loadU64 ix.ptr 0
    SolanaM.require (tag == 0) Err.invalidInstructionData
    init engine market who progId
  else do
    let (engine, market, trader, who, ix, progId) ← Input.parseStrict4 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let tag ← loadU64 ix.ptr 0
    SolanaM.require (tag - 1 < 2) Err.invalidInstructionData
    add engine market trader who progId (tag + 1)

/-! ## Reading the bytes as the engine -/

/-- Two words, the low one first. -/
def word2 (s : SvmState) (p : Ptr) : W128 := ⟨s.readU64 p, s.readU64 (p + 8)⟩

/-- The first word of an account: 0 only allocated, 1 an engine, 2 a user's account, 3 an LP's. -/
def kindOf (s : SvmState) (a : Ptr) : UInt64 := s.readU64 (a + 88)

/-- How many traders' accounts an engine has counted. -/
def count (s : SvmState) (engine : Ptr) : UInt64 := s.readU64 (engine + 208)

/-- The engine account a trader's account holds. -/
def traderOf (s : SvmState) (t : Ptr) : LAccount :=
  { capital := word2 s (t + 160), pnl := S128.ofBits (word2 s (t + 176)), pos := S128.ofBits (word2 s (t + 192)),
    entry := s.readU64 (t + 208) }

/-- **The engine the accounts stand for**: the three totals from the engine's account, and the given list of
traders' accounts. -/
def engineOf (s : SvmState) (engine : Ptr) (traders : List LAccount) : LEngine :=
  { vault := word2 s (engine + 160), insurance := word2 s (engine + 176), lossAccum := word2 s (engine + 192),
    accounts := traders }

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

The theorems assume two things about where the loader puts accounts, both true of Solana's: an account's 88 bytes
of header and 128 bytes of data do not wrap past the end of memory (`Fits`), and two different accounts do not
overlap (`Apart`; the program refuses the same account given twice). -/

/-- An account of 128 bytes does not wrap past the end of memory. -/
def Fits (a : Ptr) : Prop := a.toNat + 224 < 2 ^ 64

/-- The word at `q` is outside the 128 data bytes of the account at `a`. -/
def Outside (q a : Ptr) : Prop := q.toNat + 8 ≤ a.toNat + 88 ∨ a.toNat + 216 ≤ q.toNat

/-- Two accounts of 128 bytes do not overlap. -/
def Apart (a b : Ptr) : Prop := a.toNat + 216 ≤ b.toNat ∨ b.toNat + 216 ≤ a.toNat

theorem at_toNat {a : Ptr} {k : UInt64} (hf : Fits a) (hk : k.toNat ≤ 216) : (a + k).toNat = a.toNat + k.toNat := by
  unfold Fits at hf; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- **What every instruction has checked when it succeeds**: the signer signed; the engine's account is writable,
this program's and 128 bytes; the market's is 80 bytes with the status word of a live market. Nothing has changed
yet. -/
theorem checks_ok {engine market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checks engine market who progId s = .ok u s') :
    s.readU8 (who + 1) ≠ 0 ∧ s.readU8 (engine + 2) ≠ 0 ∧ key s (engine + 40) = key s progId ∧
    s.readU64 (engine + 80) = 128 ∧ s.readU64 (market + 80) = 80 ∧ s.readU64 (market + 160) = 1 ∧ s' = s := by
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
  exact ⟨hsig, hw, hown, by simpa using hlen, by simpa using hml, by simpa using hst, hs⟩

/-- The sixteen words of an account's data, written in a row, read back one by one. -/
theorem data_in {a : Ptr} {s : SvmState} {vs : List UInt64} (hf : Fits a) (hv : vs.length = 16) {i : Nat} {v : UInt64}
    (h : vs[i]? = some v) : (writeRow s (a + 88) vs).readU64 (a + (88 + UInt64.ofNat (8 * i))) = v := by
  have hb : (a + 88).toNat = a.toNat + 88 := at_toNat hf (by decide)
  rw [← UInt64.add_assoc]
  exact writeRow_in vs s (a + 88) i v (by unfold Fits at hf; rw [hv]; omega) h

/-- Writing an account's data leaves every word outside it as it was. -/
theorem data_out {a q : Ptr} {s : SvmState} {vs : List UInt64} (hf : Fits a) (hv : vs.length = 16)
    (hq : q.toNat + 8 < 2 ^ 64) (h : Outside q a) : (writeRow s (a + 88) vs).readU64 q = s.readU64 q := by
  have hb : (a + 88).toNat = a.toNat + 88 := at_toNat hf (by decide)
  unfold Fits at hf; unfold Outside at h
  exact writeRow_out vs s (a + 88) q (by rw [hv]; omega) hq (by rw [hv]; omega)

/-- **What `init` requires and stores.** When it succeeds, `checks_ok` held, the account was only allocated and the
signer is the authority the market stores. Afterwards the account is an engine, it stores the market's address and
the program that owns the market, it has counted no traders, and its totals are zero. No word outside the engine's
data has changed. -/
theorem init_ok {engine market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : init engine market who progId s = .ok u s') :
    checks engine market who progId s = .ok () s ∧ kindOf s engine = 0 ∧ key s (who + 8) = key s (market + 88) ∧
    kindOf s' engine = 1 ∧ key s' (engine + 96) = key s (market + 8) ∧ key s' (engine + 128) = key s (market + 40) ∧
    count s' engine = 0 ∧ (∀ rest, engineOf s' engine rest = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, rest⟩) ∧
    (∀ q : Ptr, q.toNat + 8 < 2 ^ 64 → Outside q engine → s'.readU64 q = s.readU64 q) := by
  unfold init at h
  obtain ⟨_, s1, hc, h⟩ := bind_ok h
  have hs := (checks_ok hc).2.2.2.2.2.2
  rw [hs] at h hc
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
  obtain ⟨row, hrow⟩ : ∃ row : List UInt64, row = [1, s.readU64 (market + 8), s.readU64 (market + 16),
      s.readU64 (market + 24), s.readU64 (market + 32), s.readU64 (market + 40), s.readU64 (market + 48),
      s.readU64 (market + 56), s.readU64 (market + 64), 0, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  have hl : row.length = 16 := by rw [hrow]; rfl
  have hs' : s' = writeRow s (engine + 88) row := by
    simp only [rawStoreU64, bind_apply] at h
    cases h
    simp only [hrow, writeRow, UInt64.add_assoc, UInt64.reduceAdd]
  have rd : ∀ (i : Nat) (v : UInt64), row[i]? = some v → s'.readU64 (engine + (88 + UInt64.ofNat (8 * i))) = v :=
    fun i v hv => by rw [hs']; exact data_in hf hl hv
  subst hrow
  refine ⟨hc, by simpa [kindOf] using hst, hkey, rd 0 _ rfl, ?_, ?_, rd 15 _ rfl, ?_, ?_⟩
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 1 _ rfl) (Prod.ext (rd 2 _ rfl) (Prod.ext (rd 3 _ rfl) (rd 4 _ rfl)))
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 5 _ rfl) (Prod.ext (rd 6 _ rfl) (Prod.ext (rd 7 _ rfl) (rd 8 _ rfl)))
  · intro rest
    unfold engineOf word2
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [show s'.readU64 (engine + 160) = 0 from rd 9 _ rfl, show s'.readU64 (engine + 168) = 0 from rd 10 _ rfl,
      show s'.readU64 (engine + 176) = 0 from rd 11 _ rfl, show s'.readU64 (engine + 184) = 0 from rd 12 _ rfl,
      show s'.readU64 (engine + 192) = 0 from rd 13 _ rfl, show s'.readU64 (engine + 200) = 0 from rd 14 _ rfl]
  · intro q hq ho; rw [hs']; exact data_out hf hl hq ho

/-- **What adding an account requires and stores.** When it succeeds: `checks_ok` held; the engine's account was an
engine, and the market given is its market; the trader's account was writable, this program's, 128 bytes and only
allocated; the count was not at its limit. Afterwards the trader's account has the given kind, names this engine and
the signer, and is empty; and the engine has counted one more. **No other word has changed**: not the engine's
totals, not its market, not any other trader's account. -/
theorem add_ok {engine market trader who : AccountView} {progId : Ptr} {kind : UInt64} {s s' : SvmState} {u : Unit}
    (hf : Fits engine) (ht : Fits trader) (ha : Apart engine trader)
    (h : add engine market trader who progId kind s = .ok u s') :
    checks engine market who progId s = .ok () s ∧ kindOf s engine = 1 ∧
    key s (market + 8) = key s (engine + 96) ∧ s.readU8 (trader + 2) ≠ 0 ∧ key s (trader + 40) = key s progId ∧
    s.readU64 (trader + 80) = 128 ∧ kindOf s trader = 0 ∧
    kindOf s' trader = kind ∧ key s' (trader + 96) = key s (engine + 8) ∧ key s' (trader + 128) = key s (who + 8) ∧
    traderOf s' trader = emptyAccount ∧ (count s' engine).toNat = (count s engine).toNat + 1 ∧
    (∀ q : Ptr, q.toNat + 8 < 2 ^ 64 → Outside q trader →
      (q.toNat + 8 ≤ engine.toNat + 208 ∨ engine.toNat + 216 ≤ q.toNat) → s'.readU64 q = s.readU64 q) := by
  unfold add at h
  obtain ⟨_, s1, hc, h⟩ := bind_ok h
  have hs := (checks_ok hc).2.2.2.2.2.2
  rw [hs] at h hc
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨htw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hto, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨htl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hts, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have hn' := of_decide_eq_true hn
  rw [UInt64.lt_iff_toNat_lt] at hn'
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have h208 : (engine + 208).toNat = engine.toNat + 208 := at_toNat hf (by decide)
  obtain ⟨row, hrow⟩ : ∃ row : List UInt64, row = [kind, s.readU64 (engine + 8), s.readU64 (engine + 16),
      s.readU64 (engine + 24), s.readU64 (engine + 32), s.readU64 (who + 8), s.readU64 (who + 16),
      s.readU64 (who + 24), s.readU64 (who + 32), 0, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  have hl : row.length = 16 := by rw [hrow]; rfl
  have hs' : s' = (writeRow s (trader + 88) row).writeU64 (engine + 208) (s.readU64 (engine + 208) + 1) := by
    simp only [rawStoreU64, bind_apply] at h
    cases h
    simp only [hrow, writeRow, UInt64.add_assoc, UInt64.reduceAdd]
  -- everything but the count reads as it did before the count was written
  have skip : ∀ q : Ptr, q.toNat + 8 < 2 ^ 64 → (q.toNat + 8 ≤ engine.toNat + 208 ∨ engine.toNat + 216 ≤ q.toNat) →
      s'.readU64 q = (writeRow s (trader + 88) row).readU64 q := by
    intro q hq ho
    rw [hs']
    exact writeRow_out [s.readU64 (engine + 208) + 1] _ (engine + 208) q
      (by rw [h208]; unfold Fits at hf; simp; omega) hq (by rw [h208]; simp; omega)
  have rd : ∀ (i : Nat) (v : UInt64), i < 16 → row[i]? = some v →
      s'.readU64 (trader + (88 + UInt64.ofNat (8 * i))) = v := by
    intro i v hi hv
    have hq : (trader + (88 + UInt64.ofNat (8 * i))).toNat = trader.toNat + 88 + 8 * i := by
      have e88 : (88 : UInt64).toNat = 88 := rfl
      have : (88 + UInt64.ofNat (8 * i)).toNat = 88 + 8 * i := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', e88]; omega
      rw [at_toNat ht (by omega), this]; omega
    unfold Fits at ht; unfold Apart at ha
    rw [skip _ (by omega) (by omega)]; exact data_in ht hl hv
  subst hrow
  refine ⟨hc, by simpa [kindOf] using hst, hkey, htw, hto, by simpa using htl, by simpa [kindOf] using hts,
    rd 0 _ (by decide) rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 1 _ (by decide) rfl) (Prod.ext (rd 2 _ (by decide) rfl)
      (Prod.ext (rd 3 _ (by decide) rfl) (rd 4 _ (by decide) rfl)))
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact Prod.ext (rd 5 _ (by decide) rfl) (Prod.ext (rd 6 _ (by decide) rfl)
      (Prod.ext (rd 7 _ (by decide) rfl) (rd 8 _ (by decide) rfl)))
  · unfold traderOf word2 emptyAccount
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [show s'.readU64 (trader + 160) = 0 from rd 9 _ (by decide) rfl,
      show s'.readU64 (trader + 168) = 0 from rd 10 _ (by decide) rfl,
      show s'.readU64 (trader + 176) = 0 from rd 11 _ (by decide) rfl,
      show s'.readU64 (trader + 184) = 0 from rd 12 _ (by decide) rfl,
      show s'.readU64 (trader + 192) = 0 from rd 13 _ (by decide) rfl,
      show s'.readU64 (trader + 200) = 0 from rd 14 _ (by decide) rfl,
      show s'.readU64 (trader + 208) = 0 from rd 15 _ (by decide) rfl]
  · unfold count
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [hs', readU64_writeU64_same, UInt64.toNat_add]
    omega
  · intro q hq ho1 ho2; rw [skip q hq ho2]; exact data_out ht hl hq ho1

/-- **Adding an account leaves every other trader's account as it was**: its kind, its engine, its owner and
everything in it. -/
theorem add_other {engine market trader who : AccountView} {progId : Ptr} {kind : UInt64} {s s' : SvmState} {u : Unit}
    (hf : Fits engine) (ht : Fits trader) (ha : Apart engine trader)
    (h : add engine market trader who progId kind s = .ok u s') {t : Ptr} (hft : Fits t) (h1 : Apart t trader)
    (h2 : Apart t engine) :
    traderOf s' t = traderOf s t ∧ kindOf s' t = kindOf s t ∧ key s' (t + 96) = key s (t + 96) ∧
    key s' (t + 128) = key s (t + 128) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hframe⟩ := add_ok hf ht ha h
  have r : ∀ k : UInt64, 88 ≤ k.toNat → k.toNat ≤ 208 → s'.readU64 (t + k) = s.readU64 (t + k) := by
    intro k hk1 hk2
    have hq := at_toNat (a := t) (k := k) hft (by omega)
    unfold Fits at hft; unfold Apart at h1 h2
    exact hframe _ (by omega) (by unfold Outside; omega) (by omega)
  refine ⟨?_, r 88 (by decide) (by decide), ?_, ?_⟩
  · unfold traderOf word2
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 160 (by decide) (by decide), r 168 (by decide) (by decide), r 176 (by decide) (by decide),
      r 184 (by decide) (by decide), r 192 (by decide) (by decide), r 200 (by decide) (by decide),
      r 208 (by decide) (by decide)]
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 96 (by decide) (by decide), r 104 (by decide) (by decide), r 112 (by decide) (by decide),
      r 120 (by decide) (by decide)]
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 128 (by decide) (by decide), r 136 (by decide) (by decide), r 144 (by decide) (by decide),
      r 152 (by decide) (by decide)]

/-- **Adding an account, as the engine sees it**: whatever the other traders' accounts are, the engine is the same
engine with one empty account added at the end. The engine still has the same market and owner program. -/
theorem add_engine {engine market trader who : AccountView} {progId : Ptr} {kind : UInt64} {s s' : SvmState} {u : Unit}
    (hf : Fits engine) (ht : Fits trader) (ha : Apart engine trader)
    (h : add engine market trader who progId kind s = .ok u s') (rest : List LAccount) :
    engineOf s' engine (rest ++ [traderOf s' trader])
      = { engineOf s engine rest with accounts := rest ++ [emptyAccount] } ∧
    kindOf s' engine = 1 ∧ key s' (engine + 96) = key s (engine + 96) ∧
    key s' (engine + 128) = key s (engine + 128) := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, hempty, _, hframe⟩ := add_ok hf ht ha h
  have r : ∀ k : UInt64, 88 ≤ k.toNat → k.toNat ≤ 200 → s'.readU64 (engine + k) = s.readU64 (engine + k) := by
    intro k hk1 hk2
    have hq := at_toNat (a := engine) (k := k) hf (by omega)
    unfold Fits at hf; unfold Apart at ha
    exact hframe _ (by omega) (by unfold Outside; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold engineOf word2
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [hempty, r 160 (by decide) (by decide), r 168 (by decide) (by decide), r 176 (by decide) (by decide),
      r 184 (by decide) (by decide), r 192 (by decide) (by decide), r 200 (by decide) (by decide)]
  · unfold kindOf at hk ⊢; rw [r 88 (by decide) (by decide)]; exact hk
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 96 (by decide) (by decide), r 104 (by decide) (by decide), r 112 (by decide) (by decide),
      r 120 (by decide) (by decide)]
  · unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 128 (by decide) (by decide), r 136 (by decide) (by decide), r 144 (by decide) (by decide),
      r 152 (by decide) (by decide)]

/-! ## The same, as the unbounded engine of `Soon/Engine.lean` -/

/-- The unbounded engine the accounts stand for. -/
def model (s : SvmState) (engine : Ptr) (traders : List LAccount) : Engine := (engineOf s engine traders).fix.abs

theorem emptyAccount_abs : emptyAccount.fix.abs = ⟨0, 0, 0, 0⟩ := by decide +kernel

/-- **A new engine's books balance**, at every index: with no traders it holds nothing and owes nothing. -/
theorem init_inv {engine market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit} (hf : Fits engine)
    (h : init engine market who progId s = .ok u s') (o : Nat) : Soon.Inv o (model s' engine []) := by
  obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := init_ok hf h
  unfold model; rw [hd]
  have hz : (⟨0, 0⟩ : W128).toNat = 0 := by decide
  simp [Soon.Inv, FEngine.abs, LEngine.fix, sumOf, hz]

/-- **Adding an account on chain is `Soon.Table.addAccount` with nothing in it**: the operation the game uses to
seat a player. True whatever the other traders' accounts are. -/
theorem add_model {engine market trader who : AccountView} {progId : Ptr} {kind : UInt64} {s s' : SvmState} {u : Unit}
    (hf : Fits engine) (ht : Fits trader) (ha : Apart engine trader)
    (h : add engine market trader who progId kind s = .ok u s') (rest : List LAccount) :
    model s' engine (rest ++ [traderOf s' trader]) = Table.addAccount (model s engine rest) 0 := by
  unfold model; rw [(add_engine hf ht ha h rest).1]
  simp [Table.addAccount, FEngine.abs, LEngine.fix, engineOf, emptyAccount_abs]

/-- **Adding an account keeps the engine's books balanced**, at every index. -/
theorem add_inv {engine market trader who : AccountView} {progId : Ptr} {kind : UInt64} {s s' : SvmState} {u : Unit}
    {o : Nat} (hf : Fits engine) (ht : Fits trader) (ha : Apart engine trader)
    (h : add engine market trader who progId kind s = .ok u s') {rest : List LAccount}
    (hi : Soon.Inv o (model s engine rest)) : Soon.Inv o (model s' engine (rest ++ [traderOf s' trader])) := by
  rw [add_model hf ht ha h]; exact Table.addAccount_inv 0 hi

end EngineProgram
