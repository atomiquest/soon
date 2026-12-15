import Kit
import Soon.RumorProofs

/-!
# S👀N market (on-chain): one SOON index market, no trading yet

One market account per post, owned by this program. Its 80 bytes of data, each number a u64, little-endian:

    0..32   the authority's address: who opened the market and who may rule it real
    32..40  the opening level, in millionths of a point            (`Rumor.Curve.opening`)
    40..48  the slope, in millionths of a point per whole unit     (`Rumor.Curve.slope`)
    48..56  the half-life of the bleed, in seconds                 (`Rumor.Curve.half`)
    56..64  when the market opened, Unix seconds                   (`Rumor.Market.openedAt`)
    64..72  the mark, in millionths of a point                     (`Rumor.Market.mark`)
    72..80  status: 0 uninitialized, 1 live, 2 real, 3 faded

An account that was only allocated is all zeros, which reads as uninitialized: it takes no instruction but
`open`.

Accounts: 0 the market (writable); 1 the authority, who must sign (`open`, `rule`), or anyone (`fade`).
Instruction data: four u64, little-endian: a tag and three values (ignored by `rule` and `fade`).

    tag 0  open   make an uninitialized market live: the three values are the opening level, the slope and
                  the half-life; the signer becomes its authority; the mark starts at the opening level and
                  the open time is the cluster's clock
    tag 1  rule   the authority rules the post real: the mark becomes 100 and the status real
    tag 2  fade   anyone, once the price is at or below 0.5: the mark follows the price and the status
                  becomes faded

There is no trading on chain yet, so the players' net position is zero and **the price is the bleed times the
opening level**, computed from the stored fields and the clock (`price64`, proven equal to `Rumor.price` at
net position zero). For the same reason nothing moves the mark of a live market: it is the opening level
until the market ends.

`open` refuses a line that is not `Rumor.allowed` at zero (an opening level above 99), a slope above one
point per unit, and a half-life of zero or above 2³² − 1 seconds: the bounds under which the arithmetic here
is proven not to wrap. `rule` and `fade` first bring the market up to the clock, as `soon-perp` does before
every command (`Rumor.touch`): a market whose price has fallen to 0.5 or below can no longer be ruled real,
only faded, and a market above 0.5 cannot be faded. A market that is real or faded never changes again.

A deviation from the heat oracle this replaces: `open` checks only that the status word is zero, not that all
80 bytes are. The program writes a market's bytes only in an instruction that also leaves the status nonzero,
so for an account this program owns the two are the same.

## Written for `lsk prove`, which does not yet prove this build

`lsk prove` prints `bytecode: NOT PROVEN` for this program (167 goals open, about reads of accounts after
writes to the stack; see README). What follows removed the failures found on the way and is not enough.

- `rule` and `fade` share their checks (`live`), so the 32-byte key comparison is used 3 times in the whole
  program (the prover knows it only inlined, and lean-svm inlines it up to 4 uses).
- **Every read of an account comes before the clock is read.** The clock is read into 40 bytes of stack, and
  the prover cannot tell, for an arbitrary input, that a later read of an account does not see those bytes.
  So `open` loads the signer's address before the clock and stores it after (the kit's `copyKey`, split in
  two), and `rule` checks the signature and the authority before the clock.
- The half-life is checked to be nonzero before it divides, in `live` too: Lean's `x / 0` is 0 and the
  chain's is a fault, and a refusal is the same on both.
-/

namespace Program

open LeanSVM Kit
open Soon

/-! ## The arithmetic, on 64-bit words -/

/-- Seconds since the market opened; zero if the clock is behind the opening time. -/
@[inline] def elapsed (now opened : UInt64) : UInt64 := if opened ≤ now then now - opened else 0

/-- `Rumor.bleed` on 64-bit words. A million halved twenty times is zero, so the shift is taken only below
twenty. -/
@[inline] def bleed64 (half t : UInt64) : UInt64 :=
  let k := t / half
  let base : UInt64 := if k < 20 then 1000000 >>> k else 0
  base - base * (t % half) / (2 * half)

/-- `Rumor.price` at net position zero: the bleed times the opening level. -/
@[inline] def price64 (opening half t : UInt64) : UInt64 := bleed64 half t * opening / 1000000

/-- `Rumor.follow` from the opening level down to the price `p`, `el` seconds after the open: one point a
minute (16666 millionths a second), never past the price. After 5941 seconds the step is more than 99 points
and the mark is at the price. -/
@[inline] def mark64 (opening p el : UInt64) : UInt64 :=
  if el < 5941 then
    let step := 16666 * el
    if step < opening then (if opening - step < p then p else opening - step) else p
  else p

/-! ## The instructions -/

/-- The cluster's clock, Unix seconds. -/
@[inline] def now : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-- Open a market: the account is this program's, 80 bytes, uninitialized; the line is within bounds; whoever
signs becomes its authority. The slope is stored for the trading to come; nothing here reads it. -/
@[inline] def openMarket (market auth : AccountView) (progId : Ptr) (opening slope half : UInt64) :
    SolanaM Unit := do
  requireSigner auth
  requireWritable market
  requireOwner market progId Err.illegalOwner
  let len ← AccountView.dataLen market
  SolanaM.require (len == 80) Err.invalidAccountData
  let st ← AccountView.readDataU64 market 72
  SolanaM.require (st == 0) Err.accountAlreadyInitialized
  SolanaM.require (opening ≤ 99000000) Err.invalidArgument
  SolanaM.require (slope ≤ 1000000) Err.invalidArgument
  SolanaM.require (half != 0) Err.invalidArgument
  SolanaM.require (half ≤ 4294967295) Err.invalidArgument
  let w0 ← rawLoadU64 (AccountView.keyPtr auth)
  let w1 ← rawLoadU64 (AccountView.keyPtr auth + 8)
  let w2 ← rawLoadU64 (AccountView.keyPtr auth + 16)
  let w3 ← rawLoadU64 (AccountView.keyPtr auth + 24)
  let t ← now
  rawStoreU64 (market + 88) w0
  rawStoreU64 (market + 88 + 8) w1
  rawStoreU64 (market + 88 + 16) w2
  rawStoreU64 (market + 88 + 24) w3
  AccountView.writeDataU64 market 32 opening
  AccountView.writeDataU64 market 40 slope
  AccountView.writeDataU64 market 48 half
  AccountView.writeDataU64 market 56 t
  AccountView.writeDataU64 market 64 opening
  AccountView.writeDataU64 market 72 1

/-- `rule` (tag 1) and `fade` (any other tag; the entrypoint lets only 2 through) on a live market. Both
compute the price now. `rule` needs the authority's signature and a price above 0.5; `fade` needs a price at
or below 0.5 and nobody's signature. -/
@[inline] def live (market who : AccountView) (progId : Ptr) (tag : UInt64) : SolanaM Unit := do
  requireWritable market
  requireOwner market progId Err.illegalOwner
  let len ← AccountView.dataLen market
  SolanaM.require (len == 80) Err.invalidAccountData
  let st ← AccountView.readDataU64 market 72
  SolanaM.require (st == 1) Err.invalidAccountData
  let opening ← AccountView.readDataU64 market 32
  let half ← AccountView.readDataU64 market 48
  let opened ← AccountView.readDataU64 market 56
  SolanaM.require (half != 0) Err.invalidAccountData
  if tag == 1 then do
    requireSigner who
    requireKey who (market + 88) Err.missingRequiredSignature
  let t ← now
  let el := elapsed t opened
  let p := price64 opening half el
  if tag == 1 then do
    SolanaM.require (500000 < p) Err.invalidArgument
    AccountView.writeDataU64 market 64 100000000
    AccountView.writeDataU64 market 72 2
  else do
    SolanaM.require (p ≤ 500000) Err.invalidArgument
    AccountView.writeDataU64 market 64 (mark64 opening p el)
    AccountView.writeDataU64 market 72 3

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (market, who, ix, progId) ← Input.parseStrict2 input
  SolanaM.require (ix.len == 32) Err.invalidInstructionData
  let tag ← loadU64 ix.ptr 0
  if tag == 0 then do
    let opening ← loadU64 ix.ptr 8
    let slope ← loadU64 ix.ptr 16
    let half ← loadU64 ix.ptr 24
    openMarket market who progId opening slope half
  else do
    SolanaM.require (tag < 3) Err.invalidInstructionData
    live market who progId tag

/-! ## Proofs: the arithmetic is `Soon/Rumor.lean`'s -/

theorem elapsed_toNat (now opened : UInt64) : (elapsed now opened).toNat = now.toNat - opened.toNat := by
  unfold elapsed
  split
  · rename_i h; rw [UInt64.toNat_sub_of_le _ _ h]
  · rename_i h; rw [UInt64.le_iff_toNat_le] at h; simp; omega

/-- **`bleed64` is `Rumor.bleed`** for every half-life `open` accepts and every elapsed time. -/
theorem bleed64_eq {half : UInt64} (t : UInt64) (h0 : half ≠ 0) (hb : half ≤ 4294967295) :
    (bleed64 half t).toNat = Rumor.bleed half.toNat t.toNat := by
  have hpos : 0 < half.toNat := by
    rcases Nat.eq_zero_or_pos half.toNat with hz | hp
    · exact absurd (UInt64.toNat_inj.mp (by rw [hz]; rfl)) h0
    · exact hp
  have hle : half.toNat ≤ 4294967295 := by rw [UInt64.le_iff_toNat_le] at hb; exact hb
  have hk : (t / half).toNat = t.toNat / half.toNat := UInt64.toNat_div t half
  have hr : (t % half).toNat = t.toNat % half.toNat := UInt64.toNat_mod t half
  have hrlt : t.toNat % half.toNat < half.toNat := Nat.mod_lt _ hpos
  have hbase : ((if t / half < 20 then (1000000 : UInt64) >>> (t / half) else 0 : UInt64)).toNat
      = Rumor.unit / 2 ^ (t.toNat / half.toNat) := by
    by_cases hlt : t / half < 20
    · simp only [hlt, ↓reduceIte]
      rw [UInt64.lt_iff_toNat_lt, hk] at hlt
      have h20 : (20 : UInt64).toNat = 20 := rfl
      rw [h20] at hlt
      rw [UInt64.toNat_shiftRight, hk, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      rfl
    · simp only [hlt, ↓reduceIte]
      rw [UInt64.lt_iff_toNat_lt, hk] at hlt
      have h20 : (20 : UInt64).toNat = 20 := rfl
      rw [h20] at hlt
      have hp : 2 ^ 20 ≤ 2 ^ (t.toNat / half.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
      have : Rumor.unit < 2 ^ (t.toNat / half.toNat) := Nat.lt_of_lt_of_le (by decide) hp
      rw [Nat.div_eq_of_lt this]; rfl
  unfold bleed64 Rumor.bleed
  simp only []
  generalize (if t / half < 20 then (1000000 : UInt64) >>> (t / half) else 0 : UInt64) = b at hbase ⊢
  have hbu : Rumor.unit / 2 ^ (t.toNat / half.toNat) ≤ 1000000 := Nat.div_le_self _ _
  generalize Rumor.unit / 2 ^ (t.toNat / half.toNat) = B at hbase hbu ⊢
  generalize ht : t.toNat % half.toNat = R at hr hrlt ⊢
  have hprod : B * R ≤ 1000000 * 4294967295 := Nat.mul_le_mul hbu (by omega)
  have hmul : (b * (t % half)).toNat = B * R := by
    rw [UInt64.toNat_mul, hbase, hr]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 * half).toNat = 2 * half.toNat := by
    have h22 : (2 : UInt64).toNat = 2 := rfl
    rw [UInt64.toNat_mul, h22]; exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (b * (t % half) / (2 * half)).toNat = B * R / (2 * half.toNat) := by
    rw [UInt64.toNat_div, hmul, h2]
  have hsub : B * R / (2 * half.toNat) ≤ B := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left B (show R ≤ 2 * half.toNat by omega)
    rw [Nat.mul_comm (2 * half.toNat) B]; exact this
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hdiv, hbase]; exact hsub), hdiv, hbase]

/-- **`price64` is `Rumor.price` at net position zero**, for every line `open` accepts, whatever its slope. -/
theorem price64_eq {opening half : UInt64} (slope : Nat) (t : UInt64) (ho : opening ≤ 99000000) (h0 : half ≠ 0)
    (hb : half ≤ 4294967295) :
    (price64 opening half t).toNat = Rumor.price ⟨opening.toNat, slope, half.toNat⟩ t.toNat 0 := by
  have hbl := bleed64_eq t h0 hb
  have hbu := Rumor.bleed_le_unit half.toNat t.toNat
  have hol : opening.toNat ≤ 99000000 := by rw [UInt64.le_iff_toNat_le] at ho; exact ho
  unfold price64 Rumor.price Rumor.levelE
  simp only [Rumor.unit] at hbu ⊢
  generalize Rumor.bleed half.toNat t.toNat = B at hbl hbu ⊢
  have hprod : B * opening.toNat ≤ 1000000 * 99000000 := Nat.mul_le_mul hbu hol
  have hm : (bleed64 half t * opening).toNat = B * opening.toNat := by
    rw [UInt64.toNat_mul, hbl]; exact Nat.mod_eq_of_lt (by omega)
  have hd : (bleed64 half t * opening / 1000000).toNat = B * opening.toNat / 1000000 := by
    rw [UInt64.toNat_div, hm]; rfl
  rw [hd]
  have hi : (B : Int) * ((opening.toNat : Int) * (1000000 : Nat) + (slope : Int) * 0)
      = ((B * opening.toNat * 1000000 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_zero, Int.add_zero, Int.mul_assoc]
  rw [hi, Int.toNat_natCast]
  generalize B * opening.toNat = X
  omega

/-- The price is never above the opening level: the bleed is at most one. -/
theorem price64_le {opening half : UInt64} (t : UInt64) (ho : opening ≤ 99000000) (h0 : half ≠ 0)
    (hb : half ≤ 4294967295) : price64 opening half t ≤ opening := by
  have hbl := bleed64_eq t h0 hb
  have hbu := Rumor.bleed_le_unit half.toNat t.toNat
  have hol : opening.toNat ≤ 99000000 := by rw [UInt64.le_iff_toNat_le] at ho; exact ho
  simp only [Rumor.unit] at hbu
  rw [← hbl] at hbu
  have hprod : (bleed64 half t).toNat * opening.toNat ≤ 1000000 * opening.toNat := Nat.mul_le_mul_right _ hbu
  rw [UInt64.le_iff_toNat_le]
  unfold price64
  rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have h6 : (1000000 : UInt64).toNat = 1000000 := rfl
  rw [h6]
  generalize (bleed64 half t).toNat * opening.toNat = X at hprod ⊢
  omega

/-- **`mark64` is `Rumor.follow`** from the opening level toward a price at or below it. -/
theorem mark64_eq {opening p : UInt64} (el : UInt64) (ho : opening ≤ 99000000) (hp : p ≤ opening) :
    (mark64 opening p el).toNat = Rumor.follow opening.toNat p.toNat (Rumor.markRate * el.toNat) := by
  have hol : opening.toNat ≤ 99000000 := by rw [UInt64.le_iff_toNat_le] at ho; exact ho
  have hpl : p.toNat ≤ opening.toNat := by rw [UInt64.le_iff_toNat_le] at hp; exact hp
  have hrate : Rumor.markRate = 16666 := by decide
  have h5941 : (5941 : UInt64).toNat = 5941 := rfl
  have h16666 : (16666 : UInt64).toNat = 16666 := rfl
  unfold mark64 Rumor.follow
  rw [hrate]
  by_cases hel : el < 5941
  · simp only [hel, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, h5941] at hel
    have hstep : (16666 * el).toNat = 16666 * el.toNat := by
      rw [UInt64.toNat_mul, h16666]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hs : 16666 * el < opening
    · simp only [hs, ↓reduceIte]
      have hs' := hs
      rw [UInt64.lt_iff_toNat_lt, hstep] at hs'
      have hsub : (opening - 16666 * el).toNat = opening.toNat - 16666 * el.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hs), hstep]
      by_cases hm : opening - 16666 * el < p
      · simp only [hm, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hsub] at hm
        split <;> omega
      · simp only [hm, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hsub] at hm
        rw [hsub]; split <;> omega
    · simp only [hs, ↓reduceIte]
      rw [UInt64.lt_iff_toNat_lt, hstep] at hs
      split <;> omega
  · simp only [hel, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, h5941] at hel
    split <;> omega

/-- **What `rule` and `fade` compute is `Rumor.touch`.** Take a market opened with a line `open` accepts and
never traded (net position zero, mark still at the opening level, as on chain). Bringing it up to the clock
with `Rumor.touch` gives the price `price64` computes, leaves the mark where `mark64` puts it, and fades the
market exactly when that price is at or below 0.5: the test `fade` requires and `rule` refuses. -/
theorem touch_on_chain {opening half : UInt64} (slope : Nat) (opened now : UInt64) (ho : opening ≤ 99000000)
    (h0 : half ≠ 0) (hb : half ≤ 4294967295) :
    let m := Rumor.openMarket ⟨opening.toNat, slope, half.toNat⟩ opened.toNat
    let el := elapsed now opened
    let p := price64 opening half el
    Rumor.priceAt m now.toNat 0 = p.toNat
      ∧ (Rumor.touch m now.toNat 0).mark = (mark64 opening p el).toNat
      ∧ ((Rumor.touch m now.toNat 0).status = Rumor.Status.faded ↔ p ≤ 500000)
      ∧ ((Rumor.touch m now.toNat 0).status = Rumor.Status.live ↔ 500000 < p) := by
  intro m el p
  have hprice : Rumor.priceAt m now.toNat 0 = p.toNat := by
    show Rumor.price _ (now.toNat - opened.toNat) 0 = _
    rw [← elapsed_toNat]; exact (price64_eq slope _ ho h0 hb).symm
  have hmark := mark64_eq el ho (price64_le el ho h0 hb)
  have hf : Rumor.fadedAt = 500000 := by decide
  have h5 : (500000 : UInt64).toNat = 500000 := rfl
  have hel : now.toNat - opened.toNat = el.toNat := (elapsed_toNat now opened).symm
  refine ⟨hprice, ?_, ?_, ?_⟩
  · show Rumor.follow opening.toNat (Rumor.priceAt m now.toNat 0) (Rumor.markRate * (now.toNat - opened.toNat)) = _
    rw [hprice, hel]; exact hmark.symm
  · show (if Rumor.priceAt m now.toNat 0 ≤ Rumor.fadedAt then Rumor.Status.faded else Rumor.Status.live)
      = Rumor.Status.faded ↔ _
    rw [hprice, hf, UInt64.le_iff_toNat_le, h5]
    split <;> simp_all
  · show (if Rumor.priceAt m now.toNat 0 ≤ Rumor.fadedAt then Rumor.Status.faded else Rumor.Status.live)
      = Rumor.Status.live ↔ _
    rw [hprice, hf, UInt64.lt_iff_toNat_lt, h5]
    split <;> simp_all <;> omega

/-- A line `open` accepts is `Rumor.allowed` at net position zero, and within the bounds of `Rumor.Sized`. -/
theorem open_allowed {opening slope half : UInt64} (ho : opening ≤ 99000000) (hs : slope ≤ 1000000) :
    Rumor.allowed ⟨opening.toNat, slope.toNat, half.toNat⟩ 0
      ∧ Rumor.Sized ⟨opening.toNat, slope.toNat, half.toNat⟩ := by
  have hol : opening.toNat ≤ 99000000 := by rw [UInt64.le_iff_toNat_le] at ho; exact ho
  have hsl : slope.toNat ≤ 1000000 := by rw [UInt64.le_iff_toNat_le] at hs; exact hs
  refine ⟨⟨Rumor.levelE_zero_nonneg _, ?_⟩, ⟨hol, hsl⟩⟩
  unfold Rumor.levelE
  simp only [Rumor.maxLevel, Rumor.unit]
  omega

/-! ## Proofs: what each instruction does -/

/-- The state the clock read leaves: the stack pointer 40 lower and the clock's five words written there. -/
def clocked (s : SvmState) : SvmState :=
  let b := s.stackSp - 40
  let s0 : SvmState := { s with stackSp := b }
  ((((s0.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64
    (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp

/-- When the clock read succeeds it returns the cluster's Unix time and leaves `clocked s`. -/
theorem now_ok {s s' : SvmState} {t : UInt64} (h : now s = .ok t s') :
    t = s.unixTimestamp ∧ s' = clocked s := by
  unfold now at h
  obtain ⟨buf, s1, h1, h⟩ := bind_ok h
  have e1 : buf = s.stackSp - 40 ∧ s1 = { s with stackSp := s.stackSp - 40 } := by
    simp only [stackAlloc, rawStackAlloc] at h1
    cases h1; exact ⟨by rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rc, s2, h2, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok h3
  simp only [getClock, sysGetClock] at h2
  split at h2
  · cases h2; simp at hrc
  · cases h2
    simp only [loadU64] at h
    cases h
    exact ⟨readU64_writeU64_same _ _ _, rfl⟩

/-- A market's stored words. -/
def opening (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 120)
def slope (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 128)
def half (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 136)
def openedAt (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 144)
def mark (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 152)
def status (s : SvmState) (market : AccountView) : UInt64 := s.readU64 (market + 160)

/-- Ten words written one after another from `m + 88` read back as written. -/
theorem ten_writes (m : Ptr) (hd : m ≤ 0xFFFFFFFFFFFFFF57) (s0 : SvmState) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64) :
    let s' := (((((((((s0.writeU64 (m + 88) v0).writeU64 (m + 96) v1).writeU64 (m + 104) v2).writeU64 (m + 112) v3).writeU64
      (m + 120) v4).writeU64 (m + 128) v5).writeU64 (m + 136) v6).writeU64 (m + 144) v7).writeU64 (m + 152) v8).writeU64
      (m + 160) v9
    s'.readU64 (m + 88) = v0 ∧ s'.readU64 (m + 96) = v1 ∧ s'.readU64 (m + 104) = v2 ∧ s'.readU64 (m + 112) = v3 ∧
    s'.readU64 (m + 120) = v4 ∧ s'.readU64 (m + 128) = v5 ∧ s'.readU64 (m + 136) = v6 ∧ s'.readU64 (m + 144) = v7 ∧
    s'.readU64 (m + 152) = v8 ∧ s'.readU64 (m + 160) = v9 := by
  intro s'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show SvmState.readU64 _ (m + 88) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 96) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 104) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 112) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 120) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 128) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 136) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_disjoint,
      readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 144) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 152) = _
    rw [readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
  · show SvmState.readU64 _ (m + 160) = _
    rw [readU64_writeU64_same]

/-- **What `open` does.** When it succeeds: the second account signed; the market is this program's, 80
bytes, with a status word of zero; the opening level is at most 99, the slope at most one point per unit, the
half-life between 1 and 2³² − 1. Afterwards the market stores the signer's address as its authority, the three
numbers as given, the cluster's clock as its open time, the opening level as its mark, and status live. The
one assumption is where the loader put the market: its 80 bytes do not wrap past the end of memory. -/
theorem open_ok {market auth : AccountView} {progId : Ptr} {o sl hf : UInt64} {s s' : SvmState} {u : Unit}
    (hd : market ≤ 0xFFFFFFFFFFFFFF57) (h : openMarket market auth progId o sl hf s = .ok u s') :
    s.readU8 (auth + 1) ≠ 0 ∧ key s (market + 40) = key s progId ∧ s.readU64 (market + 80) = 80 ∧
    status s market = 0 ∧ o ≤ 99000000 ∧ sl ≤ 1000000 ∧ hf ≠ 0 ∧ hf ≤ 4294967295 ∧
    key s' (market + 88) = key s (auth + 8) ∧ opening s' market = o ∧ slope s' market = sl ∧
    half s' market = hf ∧ openedAt s' market = s.unixTimestamp ∧ mark s' market = o ∧ status s' market = 1 := by
  unfold openMarket at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsl, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hh0, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hhb, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨t, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := now_ok h1
  have e0 : market + 88 + 8 = market + 96 := by rw [UInt64.add_assoc]; rfl
  have e1 : market + 88 + 16 = market + 104 := by rw [UInt64.add_assoc]; rfl
  have e2 : market + 88 + 24 = market + 112 := by rw [UInt64.add_assoc]; rfl
  have e3 : market + (ABI.accDataOffset + 32) = market + 120 := rfl
  have e4 : market + (ABI.accDataOffset + 40) = market + 128 := rfl
  have e5 : market + (ABI.accDataOffset + 48) = market + 136 := rfl
  have e6 : market + (ABI.accDataOffset + 56) = market + 144 := rfl
  have e7 : market + (ABI.accDataOffset + 64) = market + 152 := rfl
  have e8 : market + (ABI.accDataOffset + 72) = market + 160 := rfl
  simp only [AccountView.writeDataU64, rawStoreU64, bind_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8] at h
  cases h
  rw [e8] at hst
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ten_writes market hd (clocked s) (s.readU64 (AccountView.keyPtr auth))
    (s.readU64 (AccountView.keyPtr auth + 8)) (s.readU64 (AccountView.keyPtr auth + 16))
    (s.readU64 (AccountView.keyPtr auth + 24)) o sl hf s.unixTimestamp o 1
  refine ⟨hsig, hown, by simpa using hlen, by simpa [status] using hst, by simpa using ho, by simpa using hsl,
    by simpa using hh0, by simpa using hhb, ?_, r4, r5, r6, r7, r8, r9⟩
  unfold key
  rw [e0, e1, e2, r0, r1, r2, r3]
  rfl

/-- **What `rule` and `fade` do.** When `live` succeeds: the market is this program's, 80 bytes, live, with a
nonzero half-life. Write `p` for the price `price64` computes from the stored opening level, half-life and
open time and the cluster's clock.

- With tag 1 (`rule`): the second account signed and is the authority the market stores, `p` is above 0.5,
  and afterwards the mark is 100 and the status is real.
- With any other tag (`fade`; the entrypoint lets only 2 through): `p` is at or below 0.5, and afterwards the
  mark is where `mark64` puts it and the status is faded. -/
theorem live_ok {market who : AccountView} {progId : Ptr} {tag : UInt64} {s s' : SvmState} {u : Unit}
    (hd : market ≤ 0xFFFFFFFFFFFFFF57) (h : live market who progId tag s = .ok u s') :
    key s (market + 40) = key s progId ∧ s.readU64 (market + 80) = 80 ∧ status s market = 1 ∧
    half s market ≠ 0 ∧
    (tag = 1 → s.readU8 (who + 1) ≠ 0 ∧ key s (who + 8) = key s (market + 88) ∧
      500000 < price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)) ∧
      mark s' market = 100000000 ∧ status s' market = 2) ∧
    (tag ≠ 1 →
      price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)) ≤ 500000 ∧
      mark s' market = mark64 (opening s market)
        (price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)))
        (elapsed s.unixTimestamp (openedAt s market)) ∧
      status s' market = 3) := by
  have e3 : market + (ABI.accDataOffset + 32) = market + 120 := rfl
  have e5 : market + (ABI.accDataOffset + 48) = market + 136 := rfl
  have e6 : market + (ABI.accDataOffset + 56) = market + 144 := rfl
  have e7 : market + (ABI.accDataOffset + 64) = market + 152 := rfl
  have e8 : market + (ABI.accDataOffset + 72) = market + 160 := rfl
  unfold live at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hh0, hs⟩ := require_ok h1; rw [hs] at h
  rw [e8] at hst
  rw [e5] at hh0
  rw [e3, e5, e6] at h
  have hstat : status s market = 1 := by simpa [status] using hst
  have hhalf : half s market ≠ 0 := by simpa [half] using hh0
  refine ⟨hown, by simpa using hlen, hstat, hhalf, ?_, ?_⟩
  · intro ht; subst ht
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
    obtain ⟨t, s3, h3, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := now_ok h3
    obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨hp, hs⟩ := require_ok h4; rw [hs] at h
    simp only [AccountView.writeDataU64, rawStoreU64, bind_apply, e7, e8] at h
    cases h
    refine ⟨hsig, hkey, by simpa [opening, half, openedAt] using hp, ?_, ?_⟩
    · unfold mark; rw [readU64_writeU64_disjoint, readU64_writeU64_same] <;> addr_omega
    · unfold status; rw [readU64_writeU64_same]
  · intro ht
    have hb : (tag == 1) = false := by simpa using ht
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨t, s3, h3, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := now_ok h3
    obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨hp, hs⟩ := require_ok h4; rw [hs] at h
    simp only [AccountView.writeDataU64, rawStoreU64, bind_apply, e7, e8] at h
    cases h
    refine ⟨by simpa [opening, half, openedAt] using hp, ?_, ?_⟩
    · unfold mark; rw [readU64_writeU64_disjoint, readU64_writeU64_same] <;> first | addr_omega | rfl
    · unfold status; rw [readU64_writeU64_same]

/-- **`rule`.** When `live` succeeds with tag 1: the authority signed, the market was live with a price
above 0.5, and afterwards its mark is 100 and its status real. -/
theorem rule_ok {market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hd : market ≤ 0xFFFFFFFFFFFFFF57) (h : live market who progId 1 s = .ok u s') :
    s.readU8 (who + 1) ≠ 0 ∧ key s (who + 8) = key s (market + 88) ∧ key s (market + 40) = key s progId ∧
    status s market = 1 ∧
    500000 < price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)) ∧
    mark s' market = 100000000 ∧ status s' market = 2 := by
  obtain ⟨hown, _, hst, _, hr, _⟩ := live_ok hd h
  obtain ⟨hsig, hkey, hp, hm, hs⟩ := hr rfl
  exact ⟨hsig, hkey, hown, hst, hp, hm, hs⟩

/-- **`fade`.** When `live` succeeds with tag 2: nobody had to sign, the market was live with a price at or
below 0.5, and afterwards its mark is where `mark64` puts it and its status faded. -/
theorem fade_ok {market who : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hd : market ≤ 0xFFFFFFFFFFFFFF57) (h : live market who progId 2 s = .ok u s') :
    key s (market + 40) = key s progId ∧ status s market = 1 ∧
    price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)) ≤ 500000 ∧
    mark s' market = mark64 (opening s market)
      (price64 (opening s market) (half s market) (elapsed s.unixTimestamp (openedAt s market)))
      (elapsed s.unixTimestamp (openedAt s market)) ∧
    status s' market = 3 := by
  obtain ⟨hown, _, hst, _, _, hf⟩ := live_ok hd h
  obtain ⟨hp, hm, hs⟩ := hf (by decide)
  exact ⟨hown, hst, hp, hm, hs⟩

end Program
