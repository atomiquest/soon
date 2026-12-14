import Kit

/-!
# S👀N heat oracle (on-chain)

One market account per rumor, owned by this program. Its 48 bytes of data:

    0..32   the oracle authority's address
    32..40  the heat index (u64, little-endian)
    40..48  status: 0 uninitialized, 1 live, 2 confirmed, 3 denied, 4 delisted (`Soon.Status.code`)

An account that was only allocated is all zeros, which reads as uninitialized: it has no authority and takes
no instruction but `init`.

Accounts: 0 the market (writable); 1 the oracle authority, who must sign.
Instruction data: a u64 tag and a u64 value, little-endian.

    tag 0  post     set the heat index to the value
    tag 1  confirm  double the heat index and settle the market (refused if it does not fit in 64 bits)
    tag 2  deny     cut the heat index to a fifth and settle the market
    tag 3  delist   settle the market at its last index
    tag 4  init     make an all-zero market live at heat 0, with the signer as its oracle authority

`init` is refused unless all 48 bytes are zero, so a market is initialized once. Every other instruction is
refused unless the market is live, so a settled market never changes again. The rules are
the ones `Soon/Heat.lean` states and proves in pure Lean.

## Written so that `lsk prove` can check the build

The kit's prover shows that `build/soon.so` does what `entrypoint` says. Three things here are shaped for it:

- The four instructions on a live market share one `guard` (`live`), instead of each running its own. lean-svm
  inlines its 32-byte key comparison only while a program uses it at most 4 times, and the prover knows the
  comparison only inlined. With a `guard` per instruction it was used 9 times; now 3. `post`, `confirm`,
  `deny` and `delist` are still defined, each as `guard` and then its own step, and `live_post` and the three
  theorems after it show `live` is exactly them. An unknown tag is still refused before any other check.
- `confirm` doubles with lean-svm's `checkedAdd64 h h` and not the kit's `checkedMul64 h 2`, and `init` stores
  the authority with `storeKey`, a local copy of the kit's `copyKey` (`storeKey_eq`): the prover does not look
  inside those two kit helpers.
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
  SolanaM.require (st == 1) Err.invalidAccountData

/-- What `confirm` does once `guard` has passed: double the heat (refused if it does not fit) and settle. -/
@[inline] def confirmStep (market : AccountView) : SolanaM Unit := do
  let h ← AccountView.readDataU64 market 32
  let d ← checkedAdd64 h h
  AccountView.writeDataU64 market 32 d
  AccountView.writeDataU64 market 40 2

/-- What `deny` does once `guard` has passed: cut the heat to a fifth and settle. -/
@[inline] def denyStep (market : AccountView) : SolanaM Unit := do
  let h ← AccountView.readDataU64 market 32
  AccountView.writeDataU64 market 32 (h / 5)
  AccountView.writeDataU64 market 40 3

@[inline] def post (market oracle : AccountView) (progId : Ptr) (heat : UInt64) : SolanaM Unit := do
  guard market oracle progId
  AccountView.writeDataU64 market 32 heat

@[inline] def confirm (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  confirmStep market

@[inline] def deny (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  denyStep market

@[inline] def delist (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  guard market oracle progId
  AccountView.writeDataU64 market 40 4

/-- The four instructions on a live market, with the checks they share run once. `tag` is 0 to 3. -/
@[inline] def live (market oracle : AccountView) (progId : Ptr) (tag value : UInt64) : SolanaM Unit := do
  guard market oracle progId
  if tag == 0 then AccountView.writeDataU64 market 32 value
  else if tag == 1 then confirmStep market
  else if tag == 2 then denyStep market
  else AccountView.writeDataU64 market 40 4

/-- The kit's `copyKey`, written out here (see the note at the top of this file). -/
@[inline] def storeKey (dst src : Ptr) : SolanaM Unit := do
  let w0 ← rawLoadU64 src
  let w1 ← rawLoadU64 (src + 8)
  let w2 ← rawLoadU64 (src + 16)
  let w3 ← rawLoadU64 (src + 24)
  rawStoreU64 dst w0
  rawStoreU64 (dst + 8) w1
  rawStoreU64 (dst + 16) w2
  rawStoreU64 (dst + 24) w3

/-- Create the market: the account is this program's, its 48 bytes are all zero, and whoever signs becomes
its oracle authority. The market is then live at heat 0 (the heat word is already zero, so it is not
written). Any initialized market has a nonzero status word, so a second `init` is refused. -/
@[inline] def init (market oracle : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner oracle
  requireWritable market
  requireOwner market progId Err.illegalOwner
  let len ← AccountView.dataLen market
  SolanaM.require (len == 48) Err.invalidAccountData
  let w0 ← AccountView.readDataU64 market 0
  SolanaM.require (w0 == 0) Err.accountAlreadyInitialized
  let w1 ← AccountView.readDataU64 market 8
  SolanaM.require (w1 == 0) Err.accountAlreadyInitialized
  let w2 ← AccountView.readDataU64 market 16
  SolanaM.require (w2 == 0) Err.accountAlreadyInitialized
  let w3 ← AccountView.readDataU64 market 24
  SolanaM.require (w3 == 0) Err.accountAlreadyInitialized
  let h ← AccountView.readDataU64 market 32
  SolanaM.require (h == 0) Err.accountAlreadyInitialized
  let st ← AccountView.readDataU64 market 40
  SolanaM.require (st == 0) Err.accountAlreadyInitialized
  storeKey (market + 88) (AccountView.keyPtr oracle)
  AccountView.writeDataU64 market 40 1

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (market, oracle, ix, progId) ← Input.parseStrict2 input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let tag ← loadU64 ix.ptr 0
  let value ← loadU64 ix.ptr 8
  if tag == 4 then init market oracle progId
  else do
    SolanaM.require (tag < 4) Err.invalidInstructionData
    live market oracle progId tag value

/-! ## Proofs

When `post` succeeds: the oracle signed, the oracle is the authority the market stores, the market is this
program's, the market was live, the stored heat is exactly the posted value, and no other byte of memory
changed. The one assumption is where the loader put the market: its heat word does not wrap past the end of
memory. -/

theorem storeKey_eq : storeKey = copyKey := rfl

/-- `live` with tag 0, 1, 2 and 3 is `post`, `confirm`, `deny` and `delist`: sharing the guard changed how the
program is written, not what an instruction does. -/
theorem live_post (market oracle : AccountView) (progId : Ptr) (v : UInt64) :
    live market oracle progId 0 v = post market oracle progId v := rfl
theorem live_confirm (market oracle : AccountView) (progId : Ptr) (v : UInt64) :
    live market oracle progId 1 v = confirm market oracle progId := rfl
theorem live_deny (market oracle : AccountView) (progId : Ptr) (v : UInt64) :
    live market oracle progId 2 v = deny market oracle progId := rfl
theorem live_delist (market oracle : AccountView) (progId : Ptr) (v : UInt64) :
    live market oracle progId 3 v = delist market oracle progId := rfl

def heat (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 120)
def status (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 128)

theorem post_ok {market oracle : AccountView} {progId : Ptr} {v : UInt64} {s s' : SvmState} {u : Unit}
    (hd : market + 120 ≤ 0xFFFFFFFFFFFFFFF7) (h : post market oracle progId v s = .ok u s') :
    s.readU8 (oracle + 1) ≠ 0 ∧ key s (oracle + 8) = key s (market + 88) ∧
    key s (market + 40) = key s progId ∧ status s market = 1 ∧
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
  refine ⟨hsig, hkey, hown, by simpa [status] using hlive, ?_, fun x hx => mem_writeU64_outside s _ x v hd hx⟩
  unfold heat; rw [readU64_writeU64_same]

/-- When `init` succeeds: the new authority signed, the market is this program's, its data was 48 bytes, all
zero (no authority, heat 0, uninitialized); afterwards the authority is the signer's address, the heat is 0
and the market is live; and no byte of memory changed outside the 32 bytes of the authority and the 8 of the
status. The one assumption is where the loader put the market: its data does not wrap past the end of
memory. -/
theorem init_ok {market oracle : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hd : market ≤ 0xFFFFFFFFFFFFFF77) (h : init market oracle progId s = .ok u s') :
    s.readU8 (oracle + 1) ≠ 0 ∧ key s (market + 40) = key s progId ∧ s.readU64 (market + 80) = 48 ∧
    key s (market + 88) = (0, 0, 0, 0) ∧ heat s market = 0 ∧ status s market = 0 ∧
    key s' (market + 88) = key s (oracle + 8) ∧ heat s' market = 0 ∧ status s' market = 1 ∧
    (∀ x, Outside32 x (market + 88) → Outside x (market + 128) → s'.mem x = s.mem x) := by
  unfold init at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z0, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z1, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z2, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z3, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z4, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨z5, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  rw [storeKey_eq] at h1
  obtain ⟨hk, hout, _⟩ := copyKey_ok (by addr_omega) h1
  have e : market + (ABI.accDataOffset + 40) = market + 128 := rfl
  simp only [AccountView.writeDataU64, rawStoreU64, e] at h
  cases h
  have a1 : market + 88 + 8 = market + 96 := by rw [UInt64.add_assoc]; rfl
  have a2 : market + 88 + 16 = market + 104 := by rw [UInt64.add_assoc]; rfl
  have a3 : market + 88 + 24 = market + 112 := by rw [UInt64.add_assoc]; rfl
  have b : market + 128 ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  have frame : ∀ x, Outside32 x (market + 88) → Outside x (market + 128) →
      (s1.writeU64 (market + 128) 1).mem x = s.mem x := fun x h32 h8 => by
    rw [mem_writeU64_outside s1 _ x 1 b h8, hout x h32]
  have z0 : s.readU64 (market + 88) = 0 := by
    have e : market + (ABI.accDataOffset + 0) = market + 88 := rfl
    rw [e] at z0; simpa using z0
  have z1 : s.readU64 (market + 96) = 0 := by
    have e : market + (ABI.accDataOffset + 8) = market + 96 := rfl
    rw [e] at z1; simpa using z1
  have z2 : s.readU64 (market + 104) = 0 := by
    have e : market + (ABI.accDataOffset + 16) = market + 104 := rfl
    rw [e] at z2; simpa using z2
  have z3 : s.readU64 (market + 112) = 0 := by
    have e : market + (ABI.accDataOffset + 24) = market + 112 := rfl
    rw [e] at z3; simpa using z3
  have z4 : s.readU64 (market + 120) = 0 := by
    have e : market + (ABI.accDataOffset + 32) = market + 120 := rfl
    rw [e] at z4; simpa using z4
  have z5 : s.readU64 (market + 128) = 0 := by
    have e : market + (ABI.accDataOffset + 40) = market + 128 := rfl
    rw [e] at z5; simpa using z5
  refine ⟨hsig, hown, by simpa using hlen, ?_, z4, z5, ?_, ?_, ?_, frame⟩
  · unfold key; rw [a1, a2, a3, z0, z1, z2, z3]
  · refine Eq.trans ?_ hk; unfold key
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint] <;> addr_omega
  · unfold heat
    rw [readU64_congr (fun k hk => frame _ (by unfold Outside32; addr_omega) (by unfold Outside; addr_omega))]
    exact z4
  · unfold status; rw [readU64_writeU64_same]

end Program
