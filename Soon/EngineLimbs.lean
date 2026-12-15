import Soon.EngineFixed
import Soon.LimbsMargin

/-!
# S👀N risk engine on 64-bit words

`Soon/EngineFixed.lean` is the engine on Percolator's widths, with each 128-bit value held as one `BitVec 128`
and each result checked on the true number. This file is the same engine with every 128-bit value held as two
`UInt64` words and every step done by the limb arithmetic of `Soon/Limbs.lean` and `Soon/LimbsMargin.lean`.

Each operation is proven **equal** to its `EngineFixed` operation: the same result on success, and the same
error on failure (`depositL_eq`, `withdrawL_eq`, `settleAtL_eq`, `tradeL_eq`, `liquidateL_eq`). So the
refinement to `Soon/Engine.lean` composes: a limb step that succeeds is a bounded step that succeeds, which is
the unbounded step (`depositL_refines` and the others), and the engine's `_inv` theorems hold for it.

What this is not: code that runs on chain. The accounts are still a Lean list, and lean-svm compiling the limb
arithmetic correctly is tested (`scripts/limbs-test.sh`), not proven.
-/

namespace Soon.Fixed

open Soon.Limbs

/-! ## Two words as a `BitVec 128` -/

/-- The `u128` of `EngineFixed` that two words stand for. -/
def toU (w : W128) : U128 := BitVec.ofNat 128 w.toNat

/-- The `i128` of `EngineFixed` that two words stand for. -/
def toI (s : S128) : I128 := BitVec.ofInt 128 s.toInt

@[simp] theorem toU_toNat (w : W128) : (toU w).toNat = w.toNat := by
  unfold toU; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w.toNat_lt

@[simp] theorem toI_toInt (s : S128) : (toI s).toInt = s.toInt :=
  BitVec.toInt_ofInt_eq_self (by decide) (by simpa using (S128.toInt_range s).1)
    (by simpa using (S128.toInt_range s).2)

theorem zero_toInt : (⟨0, 0⟩ : S128).toInt = 0 := (S128.isZero_iff ⟨0, 0⟩).mp rfl

@[simp] theorem toI_zero : toI ⟨0, 0⟩ = 0 := by unfold toI; rw [zero_toInt]; rfl

/-! ## Checked steps, on both sides -/

/-- A limb step that may not fit, as an engine step: not fitting is `Err.overflow`. -/
def ofOpt {α : Type} (o : Option α) : Except Err α :=
  match o with
  | some a => .ok a
  | none => .error .overflow

/-- A limb step is the `u128?` of a number when it returns that number, and fails exactly when the number
does not fit. Every unsigned step below is matched to `EngineFixed` through this. -/
theorem u128?_of {o : Option W128} {n : Nat} (hok : ∀ r, o = some r → r.toNat = n)
    (hnone : o = none ↔ 2 ^ 128 ≤ n) : (ofOpt o).map toU = u128? n := by
  cases h : o with
  | none =>
    have : ¬ n < 2 ^ 128 := by have := hnone.mp h; omega
    simp [ofOpt, u128?, this, Except.map]
  | some r =>
    have hn : n < 2 ^ 128 := by
      apply Classical.byContradiction; intro c
      have := hnone.mpr (by omega); rw [h] at this; cases this
    have e := hok r h
    simp [ofOpt, u128?, hn, Except.map, toU, e]

/-- The same for signed steps and `i128?`. -/
theorem i128?_of {o : Option S128} {x : Int} (hok : ∀ r, o = some r → r.toInt = x)
    (hnone : o = none ↔ x < -(2 ^ 127) ∨ 2 ^ 127 ≤ x) : (ofOpt o).map toI = i128? x := by
  cases h : o with
  | none =>
    have : ¬ (-(2 ^ 127) ≤ x ∧ x < 2 ^ 127) := by have := hnone.mp h; omega
    unfold i128?; simp only [this, ↓reduceIte]; rfl
  | some r =>
    have hn : -(2 ^ 127) ≤ x ∧ x < 2 ^ 127 := by
      apply Classical.byContradiction; intro c
      have := hnone.mpr (by omega); rw [h] at this; cases this
    have e := hok r h
    unfold i128?; simp only [hn, and_self, ↓reduceIte]; rw [← e]; rfl

/-- A value that always fits. -/
theorem u128?_fit {n : Nat} (r : W128) (hr : r.toNat = n) : (Except.ok r : Except Err W128).map toU = u128? n := by
  have hn : n < 2 ^ 128 := hr ▸ r.toNat_lt
  simp [u128?, hn, Except.map, toU, hr]

/-- Running two chains in step: if the first steps correspond and the rest correspond, the chains do. -/
theorem sim_bind {α β α' β' : Type} (f : α → α') (g : β → β') {x : Except Err α} {x' : Except Err α'}
    {k : α → Except Err β} {k' : α' → Except Err β'} (hx : x.map f = x')
    (hk : ∀ a, (k a).map g = k' (f a)) : (x >>= k).map g = x' >>= k' := by
  subst hx
  cases x with
  | error e => rfl
  | ok a => exact hk a

/-- A step that is the same on both sides. -/
theorem map_id_eq {α : Type} {x y : Except Err α} (h : x = y) : x.map id = y := by
  subst h; cases x <;> rfl

/-- A check: both chains stop with the same error, or go on knowing the check passed. -/
theorem sim_need {β β' : Type} (g : β → β') {c : Bool} {e : Err} {k : Unit → Except Err β}
    {k' : Unit → Except Err β'} (hk : c = true → (k ()).map g = k' ()) :
    (need c e >>= k).map g = need c e >>= k' := by
  cases c with
  | false => rfl
  | true => exact hk rfl

/-! ## The state -/

structure LAccount where
  capital : W128
  pnl : S128
  pos : S128
  entry : UInt64

structure LEngine where
  vault : W128
  insurance : W128
  lossAccum : W128
  accounts : List LAccount

/-- The fixed-width account that a limb account stands for. -/
def LAccount.fix (a : LAccount) : FAccount :=
  { capital := toU a.capital, pnl := toI a.pnl, pos := toI a.pos, entry := a.entry }

/-- The fixed-width engine that a limb engine stands for. -/
def LEngine.fix (e : LEngine) : FEngine :=
  { vault := toU e.vault, insurance := toU e.insurance, lossAccum := toU e.lossAccum,
    accounts := e.accounts.map LAccount.fix }

theorem fix_get (e : LEngine) (i : Nat) : e.fix.accounts[i]? = (e.accounts[i]?).map LAccount.fix := by
  simp [LEngine.fix]

/-! ## Bounds as words -/

/-- `MAX_VAULT_TVL` as two words. -/
def vaultCap : W128 := ⟨10000000000000000, 0⟩
/-- `MAX_POSITION_ABS_Q` as two words. -/
def positionCap : W128 := ⟨100000000000000, 0⟩

theorem vaultCap_toNat : vaultCap.toNat = maxVaultTvl := by decide
theorem positionCap_toNat : positionCap.toNat = maxPositionAbs := by decide

theorem price_ok (o : UInt64) : decide (o ≤ 1000000000000) = decide (o.toNat ≤ maxOraclePrice) :=
  decide_eq_decide.mpr (by simp [UInt64.le_iff_toNat_le, maxOraclePrice])

theorem bps_ok (b : UInt64) : decide (b ≤ 10000) = decide (b.toNat ≤ maxMarginBps) :=
  decide_eq_decide.mpr (by simp [UInt64.le_iff_toNat_le, maxMarginBps])

theorem le_decide (a b : W128) : W128.le a b = decide (a.toNat ≤ b.toNat) := by
  cases h : W128.le a b
  · have : ¬ a.toNat ≤ b.toNat := fun c => by rw [(W128.le_iff a b).mpr c] at h; cases h
    simp [this]
  · simp [(W128.le_iff a b).mp h]

theorem u128?_ok_eq {n : Nat} (h : n < 2 ^ 128) : u128? n = .ok (BitVec.ofNat 128 n) := by
  unfold u128?; simp only [h, ↓reduceIte]

theorem i128?_ok_eq {x : Int} (h : -(2 ^ 127) ≤ x ∧ x < 2 ^ 127) : i128? x = .ok (BitVec.ofInt 128 x) := by
  unfold i128?; simp only [h, and_self, ↓reduceIte]

theorem i128?_err {x : Int} (h : ¬ (-(2 ^ 127) ≤ x ∧ x < 2 ^ 127)) : i128? x = .error .overflow := by
  unfold i128?; simp only [h, ↓reduceIte]

/-- The same as `sim_bind` when the two chains end in the same type. -/
theorem sim_bind_id {α α' β : Type} (f : α → α') {x : Except Err α} {x' : Except Err α'}
    {k : α → Except Err β} {k' : α' → Except Err β} (hx : x.map f = x')
    (hk : ∀ a, k a = k' (f a)) : x >>= k = x' >>= k' := by
  subst hx
  cases x with
  | error e => rfl
  | ok a => exact hk a

/-! ## The engine's steps on limbs -/

def markPnlL (pos : S128) (entry o : UInt64) : Except Err S128 := ofOpt (markPnl? pos entry o)

def settleL (o : UInt64) (a : LAccount) : Except Err LAccount := do
  need (decide (o ≤ 1000000000000)) .outOfBounds
  let m ← markPnlL a.pos a.entry o
  let pnl ← ofOpt (S128.add? a.pnl m)
  pure { a with pnl := pnl, entry := o }

def equityL (o : UInt64) (a : LAccount) : Except Err S128 := do
  let m ← markPnlL a.pos a.entry o
  ofOpt (equity? a.capital a.pnl m)

def marginOkL (o bps : UInt64) (a : LAccount) : Except Err Bool := do
  need (decide (bps ≤ 10000)) .outOfBounds
  let eq ← equityL o a
  ofOpt (marginOk? a.pos eq o bps)

theorem markPnlL_eq (p : S128) (entry o : UInt64) :
    (markPnlL p entry o).map toI = markPnlF (toI p) entry o := by
  unfold markPnlF markPnlL
  rw [toI_toInt]
  have hnone := markPnl?_none_iff p entry o
  generalize hX : ((o.toNat : Int) - (entry.toNat : Int)) * p.toInt = X at hnone ⊢
  cases h : markPnl? p entry o with
  | none =>
    have hout := hnone.mp h
    rw [i128?_err (by omega)]; rfl
  | some r =>
    have hin : -(2 ^ 127) ≤ X ∧ X < 2 ^ 127 := by
      apply Classical.byContradiction; intro c
      have := hnone.mpr (by omega); rw [h] at this; cases this
    have hr := markPnl?_ok h
    rw [hX] at hr
    rw [i128?_ok_eq hin]
    have e2 : (BitVec.ofInt 128 X).toInt = X :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simpa using hin.1) (by simpa using hin.2)
    show Except.ok (toI r) = i128? ((BitVec.ofInt 128 X).toInt.tdiv scale)
    have hs : X.tdiv scale = r.toInt := by rw [hr]; rfl
    rw [e2, hs, i128?_ok_eq (S128.toInt_range r)]; rfl

theorem settleL_eq (o : UInt64) (a : LAccount) : (settleL o a).map LAccount.fix = settleF o a.fix := by
  unfold settleL settleF
  rw [price_ok]
  refine sim_need _ (fun _ => ?_)
  refine sim_bind toI _ (markPnlL_eq a.pos a.entry o) (fun m => ?_)
  refine sim_bind toI _ ?_ (fun pnl => rfl)
  have := i128?_of (fun r h => S128.add?_ok h) (S128.add?_none_iff a.pnl m)
  simpa [LAccount.fix] using this

theorem equityL_eq (o : UInt64) (a : LAccount) : (equityL o a).map toI = equityF o a.fix := by
  unfold equityL equityF
  refine sim_bind toI _ (markPnlL_eq a.pos a.entry o) (fun m => ?_)
  have := i128?_of (fun r h => equity?_ok h) (equity?_none_iff a.capital a.pnl m)
  simpa [LAccount.fix] using this

/-- The limb margin comparison is the last three steps of `marginOkF`. -/
theorem margin_tail (pos eq : S128) (o bps : UInt64) :
    ofOpt (marginOk? pos eq o bps) =
      (u128? (pos.toInt.natAbs * o.toNat * bps.toNat) >>= fun need' =>
        u128? (eq.toInt.toNat * 10000 * 1000000) >>= fun have' =>
          pure (decide (need'.toNat ≤ have'.toNat) && decide (0 ≤ eq.toInt))) := by
  have hnone := marginOk?_none_iff pos eq o bps
  generalize hNe : pos.toInt.natAbs * o.toNat * bps.toNat = N at hnone ⊢
  generalize hA : eq.toInt.toNat * 10000 * 1000000 = A at hnone ⊢
  cases h : marginOk? pos eq o bps with
  | none =>
    have hout := hnone.mp h
    by_cases hN : N < 2 ^ 128
    · rw [u128?_ok_eq hN, u128?_overflow (by omega)]; rfl
    · rw [u128?_overflow (by omega)]; rfl
  | some b =>
    have hN : N < 2 ^ 128 := by
      apply Classical.byContradiction; intro c
      have := hnone.mpr (Or.inl (by omega)); rw [h] at this; cases this
    have hA' : A < 2 ^ 128 := by
      apply Classical.byContradiction; intro c
      have := hnone.mpr (Or.inr (by omega)); rw [h] at this; cases this
    have hb := marginOk?_ok h
    rw [hA, hNe] at hb
    rw [u128?_ok_eq hN, u128?_ok_eq hA']
    show Except.ok b = Except.ok (decide ((BitVec.ofNat 128 N).toNat ≤ (BitVec.ofNat 128 A).toNat) && decide (0 ≤ eq.toInt))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hA']
    congr 1
    rw [Bool.eq_iff_iff, hb]
    simp

theorem marginOkL_eq (o bps : UInt64) (a : LAccount) : marginOkL o bps a = marginOkF o bps a.fix := by
  unfold marginOkL marginOkF
  rw [bps_ok]
  have key : ∀ {k k' : Unit → Except Err Bool}, (k () = k' ()) →
      (need (decide (bps.toNat ≤ maxMarginBps)) Err.outOfBounds >>= k) =
      (need (decide (bps.toNat ≤ maxMarginBps)) Err.outOfBounds >>= k') := by
    intro k k' h
    cases decide (bps.toNat ≤ maxMarginBps) with
    | false => rfl
    | true => exact h
  refine key ?_
  refine sim_bind_id toI (equityL_eq o a) (fun eq => ?_)
  rw [margin_tail]
  simp [LAccount.fix]

/-! ## The five operations on limbs -/

def depositL (e : LEngine) (i : Nat) (amt : W128) : Except Err LEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let vault ← ofOpt (W128.add? e.vault amt)
    need (W128.le vault vaultCap) .outOfBounds
    let capital ← ofOpt (W128.add? a.capital amt)
    pure { e with vault := vault, accounts := e.accounts.set i { a with capital := capital } }

def settleAtL (e : LEngine) (i : Nat) (o : UInt64) : Except Err LEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let s ← settleL o a
    pure { e with accounts := e.accounts.set i s }

/-- The end of every operation: the same engine on both sides. -/
theorem fix_set (e : LEngine) (i : Nat) (a : LAccount) :
    (e.accounts.set i a).map LAccount.fix = (e.accounts.map LAccount.fix).set i a.fix := by
  simp [List.map_set]

theorem depositL_eq (e : LEngine) (i : Nat) (amt : W128) :
    (depositL e i amt).map LEngine.fix = depositF e.fix i (toU amt) := by
  unfold depositL depositF
  rw [fix_get]
  cases ha : e.accounts[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map]
    refine sim_bind toU _ ?_ (fun vault => ?_)
    · simpa [LEngine.fix] using u128?_of (fun r h => W128.add?_ok h) (W128.add?_none_iff e.vault amt)
    · rw [le_decide, vaultCap_toNat, toU_toNat]
      refine sim_need _ (fun _ => ?_)
      refine sim_bind toU _ ?_ (fun capital => ?_)
      · simpa [LAccount.fix] using u128?_of (fun r h => W128.add?_ok h) (W128.add?_none_iff a.capital amt)
      · simp [Except.map, pure, Except.pure, LEngine.fix, LAccount.fix, List.map_set]

theorem settleAtL_eq (e : LEngine) (i : Nat) (o : UInt64) :
    (settleAtL e i o).map LEngine.fix = settleAtF e.fix i o := by
  unfold settleAtL settleAtF
  rw [fix_get]
  cases ha : e.accounts[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map]
    refine sim_bind LAccount.fix _ (settleL_eq o a) (fun s => ?_)
    simp [Except.map, pure, Except.pure, LEngine.fix, List.map_set]

def withdrawL (e : LEngine) (i : Nat) (amt : W128) (o bps : UInt64) : Except Err LEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    need (decide (o ≤ 1000000000000)) .outOfBounds
    need (W128.le amt a.capital && W128.le amt e.vault) .refused
    let capital ← (pure (tsub a.capital amt) : Except Err W128)
    let vault ← (pure (tsub e.vault amt) : Except Err W128)
    let a' := { a with capital := capital }
    let ok ← marginOkL o bps a'
    need ok .refused
    pure { e with vault := vault, accounts := e.accounts.set i a' }

theorem withdrawL_eq (e : LEngine) (i : Nat) (amt : W128) (o bps : UInt64) :
    (withdrawL e i amt o bps).map LEngine.fix = withdrawF e.fix i (toU amt) o bps := by
  unfold withdrawL withdrawF
  rw [fix_get]
  cases ha : e.accounts[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map]
    rw [price_ok]
    refine sim_need _ (fun _ => ?_)
    rw [le_decide, le_decide]
    have e1 : (LAccount.fix a).capital.toNat = a.capital.toNat := by simp [LAccount.fix]
    have e2 : (LEngine.fix e).vault.toNat = e.vault.toNat := by simp [LEngine.fix]
    rw [e1, e2, toU_toNat]
    refine sim_need _ (fun _ => ?_)
    refine sim_bind toU _ (u128?_fit _ (tsub_toNat a.capital amt)) (fun capital => ?_)
    refine sim_bind toU _ (u128?_fit _ (tsub_toNat e.vault amt)) (fun vault => ?_)
    refine sim_bind id _ ?_ (fun ok => ?_)
    · exact map_id_eq (marginOkL_eq o bps _)
    · refine sim_need _ (fun _ => ?_)
      simp [Except.map, pure, Except.pure, LEngine.fix, LAccount.fix, List.map_set]

/-- The trade PnL step: `EngineFixed` writes the product and the division as two steps, which together are
`markPnlF` of the size at the execution price. -/
theorem sim_mark {β β' : Type} (g : β → β') (p : S128) (entry o : UInt64) {k : S128 → Except Err β}
    {k' : I128 → Except Err β'} (hk : ∀ m, (k m).map g = k' (toI m)) :
    (markPnlL p entry o >>= k).map g =
      (i128? (((o.toNat : Int) - (entry.toNat : Int)) * (toI p).toInt) >>= fun prod =>
        i128? (prod.toInt.tdiv scale) >>= k') := by
  have h := sim_bind toI g (markPnlL_eq p entry o) hk
  rw [h]; unfold markPnlF
  cases i128? (((o.toNat : Int) - (entry.toNat : Int)) * (toI p).toInt) <;> rfl

def tradeL (e : LEngine) (u lp : Nat) (size : S128) (exec o bps : UInt64) : Except Err LEngine :=
  match e.accounts[u]?, e.accounts[lp]? with
  | some au, some al => do
    need (decide (exec ≤ 1000000000000)) .outOfBounds
    need (decide (u ≠ lp)) .refused
    let su ← settleL o au
    let sl ← settleL o al
    let tp ← markPnlL size exec o
    let posU ← ofOpt (S128.add? au.pos size)
    let posL ← ofOpt (S128.sub? al.pos size)
    need (W128.le (S128.natAbs posU) positionCap && W128.le (S128.natAbs posL) positionCap) .outOfBounds
    let pnlU ← ofOpt (S128.add? su.pnl tp)
    let pnlL ← ofOpt (S128.sub? sl.pnl tp)
    let au' := { su with pos := posU, pnl := pnlU }
    let al' := { sl with pos := posL, pnl := pnlL }
    let okU ← marginOkL o bps au'
    let okL ← marginOkL o bps al'
    need (okU && okL) .refused
    pure { e with accounts := (e.accounts.set u au').set lp al' }
  | _, _ => .error .noAccount

theorem tradeL_eq (e : LEngine) (u lp : Nat) (size : S128) (exec o bps : UInt64) :
    (tradeL e u lp size exec o bps).map LEngine.fix = tradeF e.fix u lp (toI size) exec o bps := by
  unfold tradeL tradeF
  rw [fix_get, fix_get]
  cases hu : e.accounts[u]? with
  | none => rfl
  | some au =>
    cases hl : e.accounts[lp]? with
    | none => rfl
    | some al =>
      simp only [Option.map]
      rw [price_ok]
      refine sim_need _ (fun _ => ?_)
      refine sim_need _ (fun _ => ?_)
      refine sim_bind LAccount.fix _ (settleL_eq o au) (fun su => ?_)
      refine sim_bind LAccount.fix _ (settleL_eq o al) (fun sl => ?_)
      refine sim_mark _ size exec o (fun tp => ?_)
      refine sim_bind toI _ ?_ (fun posU => ?_)
      · simpa [LAccount.fix] using i128?_of (fun r h => S128.add?_ok h) (S128.add?_none_iff au.pos size)
      refine sim_bind toI _ ?_ (fun posL => ?_)
      · simpa [LAccount.fix] using i128?_of (fun r h => S128.sub?_ok h) (S128.sub?_none_iff al.pos size)
      rw [le_decide, le_decide, positionCap_toNat, S128.natAbs_toNat, S128.natAbs_toNat, toI_toInt, toI_toInt]
      refine sim_need _ (fun _ => ?_)
      refine sim_bind toI _ ?_ (fun pnlU => ?_)
      · simpa [LAccount.fix] using i128?_of (fun r h => S128.add?_ok h) (S128.add?_none_iff su.pnl tp)
      refine sim_bind toI _ ?_ (fun pnlL => ?_)
      · simpa [LAccount.fix] using i128?_of (fun r h => S128.sub?_ok h) (S128.sub?_none_iff sl.pnl tp)
      refine sim_bind id _ ?_ (fun okU => ?_)
      · exact map_id_eq (marginOkL_eq o bps _)
      refine sim_bind id _ ?_ (fun okL => ?_)
      · exact map_id_eq (marginOkL_eq o bps _)
      refine sim_need _ (fun _ => ?_)
      simp [Except.map, pure, Except.pure, LEngine.fix, LAccount.fix, List.map_set]

def liquidateL (e : LEngine) (i : Nat) (o maintBps : UInt64) : Except Err LEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let s ← settleL o a
    let healthy ← marginOkL o maintBps s
    need (!healthy) .refused
    if S128.isNeg s.pnl then do
      let owed ← (pure (S128.natAbs s.pnl) : Except Err W128)
      let pay ← (pure (W128.min s.capital owed) : Except Err W128)
      let lossAccum ← ofOpt (W128.add? e.lossAccum (tsub owed pay))
      let capital ← (pure (tsub s.capital pay) : Except Err W128)
      pure { e with lossAccum := lossAccum,
                    accounts := e.accounts.set i { capital := capital, pnl := ⟨0, 0⟩, pos := ⟨0, 0⟩, entry := o } }
    else
      pure { e with accounts := e.accounts.set i { s with pos := ⟨0, 0⟩ } }

theorem liquidateL_eq (e : LEngine) (i : Nat) (o m : UInt64) :
    (liquidateL e i o m).map LEngine.fix = liquidateF e.fix i o m := by
  unfold liquidateL liquidateF
  rw [fix_get]
  cases ha : e.accounts[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map]
    refine sim_bind LAccount.fix _ (settleL_eq o a) (fun s => ?_)
    refine sim_bind id _ ?_ (fun healthy => ?_)
    · exact map_id_eq (marginOkL_eq o m _)
    refine sim_need _ (fun _ => ?_)
    have hn := S128.isNeg_iff s.pnl
    have hp : (LAccount.fix s).pnl.toInt = s.pnl.toInt := by simp [LAccount.fix]
    cases hneg : S128.isNeg s.pnl with
    | false =>
      have hpos : 0 ≤ s.pnl.toInt := by
        have : ¬ s.pnl.toInt < 0 := fun c => by have := hn.mpr c; rw [hneg] at this; cases this
        omega
      simp only [Bool.false_eq_true, ↓reduceIte, hp, hpos]
      simp [Except.map, pure, Except.pure, LEngine.fix, LAccount.fix, List.map_set]
    | true =>
      have hlt : s.pnl.toInt < 0 := hn.mp hneg
      have hnot : ¬ (0 ≤ s.pnl.toInt) := by omega
      simp only [↓reduceIte, hp, hnot]
      refine sim_bind toU _ (u128?_fit _ (by rw [S128.natAbs_toNat]; omega)) (fun owed => ?_)
      refine sim_bind toU _ (u128?_fit _ (by rw [W128.min_toNat]; simp [LAccount.fix])) (fun pay => ?_)
      refine sim_bind toU _ ?_ (fun la => ?_)
      · have := u128?_of (fun r h => W128.add?_ok h) (W128.add?_none_iff e.lossAccum (tsub owed pay))
        simpa [LEngine.fix, tsub_toNat] using this
      refine sim_bind toU _ (u128?_fit _ (by rw [tsub_toNat]; simp [LAccount.fix])) (fun cap => ?_)
      simp [Except.map, pure, Except.pure, LEngine.fix, LAccount.fix, List.map_set]

/-! ## The refinement composes

A limb step that succeeds is the `EngineFixed` step, which is the step of `Soon/Engine.lean`. `abs` is the
unbounded engine a limb engine stands for. -/

/-- The unbounded engine a limb engine stands for. -/
def LEngine.abs (e : LEngine) : Engine := e.fix.abs

private theorem ok_of_map {e' : LEngine} {x : Except Err LEngine} {y : Except Err FEngine}
    (h : x = .ok e') (heq : x.map LEngine.fix = y) : y = .ok e'.fix := by
  subst h; exact heq.symm

theorem depositL_refines {e e' : LEngine} {i : Nat} {amt : W128} (h : depositL e i amt = .ok e') :
    deposit e.abs i amt.toNat = some e'.abs := by
  have := depositF_refines (ok_of_map h (depositL_eq e i amt))
  rwa [toU_toNat] at this

theorem withdrawL_refines {e e' : LEngine} {i : Nat} {amt : W128} {o bps : UInt64}
    (h : withdrawL e i amt o bps = .ok e') : withdraw e.abs i amt.toNat o.toNat bps.toNat = some e'.abs := by
  have := withdrawF_refines (ok_of_map h (withdrawL_eq e i amt o bps))
  rwa [toU_toNat] at this

theorem settleAtL_refines {e e' : LEngine} {i : Nat} {o : UInt64} (h : settleAtL e i o = .ok e') :
    ∃ a, e.abs.accounts[i]? = some a ∧
      e'.abs = { e.abs with accounts := e.abs.accounts.set i (settle o.toNat a) } :=
  settleAtF_refines (ok_of_map h (settleAtL_eq e i o))

theorem tradeL_refines {e e' : LEngine} {u lp : Nat} {size : S128} {exec o bps : UInt64}
    (h : tradeL e u lp size exec o bps = .ok e') :
    trade e.abs u lp size.toInt exec.toNat o.toNat bps.toNat = some e'.abs := by
  have := tradeF_refines (ok_of_map h (tradeL_eq e u lp size exec o bps))
  rwa [toI_toInt] at this

theorem liquidateL_refines {e e' : LEngine} {i : Nat} {o m : UInt64} (h : liquidateL e i o m = .ok e') :
    liquidate e.abs i o.toNat m.toNat = some e'.abs :=
  liquidateF_refines (ok_of_map h (liquidateL_eq e i o m))

/-- So the balance sheet carries over to the engine on limbs, as it stands in `Soon/Engine.lean`. -/
theorem depositL_inv {e e' : LEngine} {i : Nat} {amt : W128} {o : Nat} (h : depositL e i amt = .ok e')
    (hi : Inv o e.abs) : Inv o e'.abs := deposit_inv (depositL_refines h) hi

theorem withdrawL_inv {e e' : LEngine} {i : Nat} {amt : W128} {o' bps : UInt64} {o : Nat}
    (h : withdrawL e i amt o' bps = .ok e') (hi : Inv o e.abs) : Inv o e'.abs :=
  withdraw_inv (withdrawL_refines h) hi

theorem settleAtL_inv {e e' : LEngine} {i : Nat} {o : UInt64} (h : settleAtL e i o = .ok e')
    (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs := by
  obtain ⟨a, ha, he⟩ := settleAtL_refines h
  rw [he]; exact settle_inv ha hi

theorem tradeL_inv {e e' : LEngine} {u lp : Nat} {size : S128} {exec o bps : UInt64}
    (h : tradeL e u lp size exec o bps = .ok e') (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs :=
  trade_inv (tradeL_refines h) hi

theorem liquidateL_inv {e e' : LEngine} {i : Nat} {o m : UInt64} (h : liquidateL e i o m = .ok e')
    (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs := liquidate_inv (liquidateL_refines h) hi

end Soon.Fixed
