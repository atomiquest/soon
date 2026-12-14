import Kit

/-!
# S👀N heat oracle (on-chain)

One market account per rumor, owned by this program. Its 48 bytes of data:

    0..32   the oracle authority's address
    32..40  the heat index (u64, little-endian)
    40..48  status: 0 live, 1 confirmed, 2 denied, 3 delisted

Accounts: 0 the market (writable); 1 the oracle authority, who must sign.
Instruction data: a u64 tag and a u64 value, little-endian.

    tag 0  post     set the heat index to the value
    tag 1  confirm  double the heat index and settle the market (refused if it does not fit in 64 bits)
    tag 2  deny     cut the heat index to a fifth and settle the market
    tag 3  delist   settle the market at its last index

Every instruction is refused unless the market is live, so a settled market never changes again. The rules are
the ones `Soon/Heat.lean` states and proves in pure Lean.
-/

namespace Program

open LeanSVM Kit

/-- The checks every instruction makes: the oracle signed and is the authority the market stores, the market
is this program's and is still live. -/
@[inline] def guard (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner oracle
  requireWritable market
  requireOwner market progId Err.illegalOwner
  let len ← AccountView.dataLen market
  SolanaM.require (len == 48) Err.invalidAccountData
  requireKey oracle (market + 88) Err.missingRequiredSignature
  let st ← AccountView.readDataU64 market 40
  SolanaM.require (st == 0) Err.invalidAccountData

@[inline] def post (market oracle : AccountView) (progId : Ptr) (heat : UInt64) : SolanaM Unit := do
  guard market oracle progId
  AccountView.writeDataU64 market 32 heat

@[inline] def confirm (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  let h ← AccountView.readDataU64 market 32
  let d ← checkedMul64 h 2
  AccountView.writeDataU64 market 32 d
  AccountView.writeDataU64 market 40 1

@[inline] def deny (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  let h ← AccountView.readDataU64 market 32
  AccountView.writeDataU64 market 32 (h / 5)
  AccountView.writeDataU64 market 40 2

@[inline] def delist (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  AccountView.writeDataU64 market 40 3

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (market, oracle, ix, progId) ← Input.parseStrict2 input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let tag ← loadU64 ix.ptr 0
  let value ← loadU64 ix.ptr 8
  if tag == 0 then post market oracle progId value
  else if tag == 1 then confirm market oracle progId
  else if tag == 2 then deny market oracle progId
  else if tag == 3 then delist market oracle progId
  else SolanaM.require false Err.invalidInstructionData

/-! ## Proof

When `post` succeeds: the oracle signed, the oracle is the authority the market stores, the market is this
program's, the market was live, the stored heat is exactly the posted value, and no other byte of memory
changed. The one assumption is where the loader put the market: its heat word does not wrap past the end of
memory. -/

def heat (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 120)

theorem post_ok {market oracle : AccountView} {progId : Ptr} {v : UInt64} {s s' : SvmState} {u : Unit}
    (hd : market + 120 ≤ 0xFFFFFFFFFFFFFFF7) (h : post market oracle progId v s = .ok u s') :
    s.readU8 (oracle + 1) ≠ 0 ∧ key s (oracle + 8) = key s (market + 88) ∧
    key s (market + 40) = key s progId ∧ s.readU64 (market + 128) = 0 ∧
    heat s' market = v ∧ (∀ x, Outside x (market + 120) → s'.mem x = s.mem x) := by
  unfold post at h
  obtain ⟨_, sg, g, h⟩ := bind_ok h
  unfold guard at g
  obtain ⟨_, s1, h1, g⟩ := bind_ok g; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at g
  obtain ⟨_, s1, h1, g⟩ := bind_ok g; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at g
  obtain ⟨_, s1, h1, g⟩ := bind_ok g; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at g
  have g := load64_ok g
  obtain ⟨_, s1, h1, g⟩ := bind_ok g; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at g
  obtain ⟨_, s1, h1, g⟩ := bind_ok g; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at g
  have g := load64_ok g
  obtain ⟨hlive, hs⟩ := require_ok g; rw [hs] at h
  have e : market + (ABI.accDataOffset + 32) = market + 120 := rfl
  have e2 : market + (ABI.accDataOffset + 40) = market + 128 := rfl
  simp only [AccountView.writeDataU64, rawStoreU64, e] at h
  simp only [e2] at hlive
  cases h
  refine ⟨hsig, hkey, hown, by simpa using hlive, ?_, fun x hx => mem_writeU64_outside s _ x v hd hx⟩
  unfold heat; rw [readU64_writeU64_same]

end Program
