import Soon.Engine

/-!
# S👀N risk engine in fixed width

`Soon/Engine.lean` computes with unbounded `Nat` and `Int`. This file is the same engine on the widths
Percolator uses: `u64` prices, `u128` capital, vault and loss, `i128` PnL and positions. Every value an
operation computes is checked against its width; one that does not fit is an error (`Err.overflow`), never a
wrapped number. Percolator's bounds are checked too: prices at most `MAX_ORACLE_PRICE`, positions at most
`MAX_POSITION_ABS_Q`, the vault at most `MAX_VAULT_TVL`, margins at most `MAX_MARGIN_BPS`.

Nothing about conservation is proven again here. Each bounded operation is proven to **refine** the unbounded
one: when it succeeds, the unbounded operation succeeds on the same numbers with the same result
(`depositF_refines`, `withdrawF_refines`, `settleAtF_refines`, `tradeF_refines`, `liquidateF_refines`). The
`_inv` theorems of `Soon/Engine.lean` then hold for it as they stand (`depositF_inv` and the others).

How a value is held: `U128` and `I128` are `BitVec 128`, read as unsigned (`toNat`) and two's complement
(`toInt`). A checked step computes the true result as a number and stores it only if it is in range (`u128?`,
`i128?`), which is what Rust's `checked_add` and `checked_mul` do. lean-svm compiles 64-bit words only, so on
chain a 128-bit value will be two `u64` limbs (as Percolator's account layout and `Kit/MulDiv.lean` do); that
limb arithmetic is not written here. This file fixes what it must compute and when it must refuse.
-/

namespace Soon.Fixed

abbrev U128 := BitVec 128
/-- A 128-bit two's complement number: read it with `toInt`. -/
abbrev I128 := BitVec 128

/-- Percolator's `MAX_ORACLE_PRICE`. -/
def maxOraclePrice : Nat := 1000000000000
/-- Percolator's `MAX_POSITION_ABS_Q`. -/
def maxPositionAbs : Nat := 100000000000000
/-- Percolator's `MAX_VAULT_TVL`. -/
def maxVaultTvl : Nat := 10000000000000000
/-- Percolator's `MAX_MARGIN_BPS`. -/
def maxMarginBps : Nat := 10000

inductive Err where
  /-- A result does not fit its width. -/
  | overflow
  /-- A price above `MAX_ORACLE_PRICE`, a position above `MAX_POSITION_ABS_Q`, a vault above `MAX_VAULT_TVL`
  or a margin above `MAX_MARGIN_BPS`. -/
  | outOfBounds
  | noAccount
  /-- The unbounded engine refuses this too: not enough capital or margin, a trade with oneself, a
  liquidation of a healthy account. -/
  | refused
deriving Repr, DecidableEq

/-! ## Checked values -/

/-- Store a natural number as a `u128`, or fail if it does not fit. -/
def u128? (n : Nat) : Except Err U128 := if n < 2 ^ 128 then .ok (BitVec.ofNat 128 n) else .error .overflow

/-- Store an integer as an `i128`, or fail if it does not fit. -/
def i128? (x : Int) : Except Err I128 :=
  if -(2 ^ 127) ≤ x ∧ x < 2 ^ 127 then .ok (BitVec.ofInt 128 x) else .error .overflow

/-- Fail with `e` unless `c` holds. -/
def need (c : Bool) (e : Err) : Except Err Unit := if c then .ok () else .error e

theorem u128?_ok {n : Nat} {v : U128} (h : u128? n = .ok v) : v.toNat = n := by
  unfold u128? at h; split at h
  · cases h; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by assumption)
  · cases h

theorem i128?_ok {x : Int} {v : I128} (h : i128? x = .ok v) : v.toInt = x := by
  unfold i128? at h; split at h
  · rename_i hx; cases h
    exact BitVec.toInt_ofInt_eq_self (by decide) (by simpa using hx.1) (by simpa using hx.2)
  · cases h

theorem need_ok {c : Bool} {e : Err} {u : Unit} (h : need c e = .ok u) : c = true := by
  unfold need at h; split at h
  · assumption
  · cases h

theorem bind_ok {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## The state -/

structure FAccount where
  capital : U128
  pnl : I128
  pos : I128
  entry : UInt64

structure FEngine where
  vault : U128
  insurance : U128
  lossAccum : U128
  accounts : List FAccount

/-- The numbers a bounded account stands for. -/
def FAccount.abs (a : FAccount) : Account :=
  { capital := a.capital.toNat, pnl := a.pnl.toInt, pos := a.pos.toInt, entry := a.entry.toNat }

/-- The unbounded engine a bounded one stands for. -/
def FEngine.abs (e : FEngine) : Engine :=
  { vault := e.vault.toNat, insurance := e.insurance.toNat, lossAccum := e.lossAccum.toNat,
    accounts := e.accounts.map FAccount.abs }

theorem abs_get (e : FEngine) (i : Nat) : e.abs.accounts[i]? = (e.accounts[i]?).map FAccount.abs := by
  simp [FEngine.abs]

theorem abs_set (l : List FAccount) (i : Nat) (a : FAccount) :
    (l.set i a).map FAccount.abs = (l.map FAccount.abs).set i a.abs := by
  simp [List.map_set]

/-! ## Operations -/

/-- `markPnl` in `i128`: the product and the quotient must both fit. -/
def markPnlF (pos : I128) (entry o : UInt64) : Except Err I128 := do
  let prod ← i128? (((o.toNat : Int) - (entry.toNat : Int)) * pos.toInt)
  i128? (prod.toInt.tdiv scale)

/-- `settle`: realize the mark into `pnl`. -/
def settleF (o : UInt64) (a : FAccount) : Except Err FAccount := do
  need (decide (o.toNat ≤ maxOraclePrice)) .outOfBounds
  let m ← markPnlF a.pos a.entry o
  let pnl ← i128? (a.pnl.toInt + m.toInt)
  pure { a with pnl := pnl, entry := o }

/-- `equityAt` in `i128`. -/
def equityF (o : UInt64) (a : FAccount) : Except Err I128 := do
  let m ← markPnlF a.pos a.entry o
  i128? ((a.capital.toNat : Int) + a.pnl.toInt + m.toInt)

/-- `marginOk`: both sides of the comparison must fit `u128`. -/
def marginOkF (o bps : UInt64) (a : FAccount) : Except Err Bool := do
  need (decide (bps.toNat ≤ maxMarginBps)) .outOfBounds
  let eq ← equityF o a
  let need' ← u128? (a.pos.toInt.natAbs * o.toNat * bps.toNat)
  let have' ← u128? (eq.toInt.toNat * 10000 * 1000000)
  pure (decide (need'.toNat ≤ have'.toNat) && decide (0 ≤ eq.toInt))

def depositF (e : FEngine) (i : Nat) (amt : U128) : Except Err FEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let vault ← u128? (e.vault.toNat + amt.toNat)
    need (decide (vault.toNat ≤ maxVaultTvl)) .outOfBounds
    let capital ← u128? (a.capital.toNat + amt.toNat)
    pure { e with vault := vault, accounts := e.accounts.set i { a with capital := capital } }

def withdrawF (e : FEngine) (i : Nat) (amt : U128) (o bps : UInt64) : Except Err FEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    need (decide (o.toNat ≤ maxOraclePrice)) .outOfBounds
    need (decide (amt.toNat ≤ a.capital.toNat) && decide (amt.toNat ≤ e.vault.toNat)) .refused
    let capital ← u128? (a.capital.toNat - amt.toNat)
    let vault ← u128? (e.vault.toNat - amt.toNat)
    let a' := { a with capital := capital }
    let ok ← marginOkF o bps a'
    need ok .refused
    pure { e with vault := vault, accounts := e.accounts.set i a' }

/-- Settle one account to the oracle, as an engine operation. -/
def settleAtF (e : FEngine) (i : Nat) (o : UInt64) : Except Err FEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let s ← settleF o a
    pure { e with accounts := e.accounts.set i s }

def tradeF (e : FEngine) (u lp : Nat) (size : I128) (exec o bps : UInt64) : Except Err FEngine :=
  match e.accounts[u]?, e.accounts[lp]? with
  | some au, some al => do
    need (decide (exec.toNat ≤ maxOraclePrice)) .outOfBounds
    need (decide (u ≠ lp)) .refused
    let su ← settleF o au
    let sl ← settleF o al
    let prod ← i128? (((o.toNat : Int) - (exec.toNat : Int)) * size.toInt)
    let tp ← i128? (prod.toInt.tdiv scale)
    let posU ← i128? (au.pos.toInt + size.toInt)
    let posL ← i128? (al.pos.toInt - size.toInt)
    need (decide (posU.toInt.natAbs ≤ maxPositionAbs) && decide (posL.toInt.natAbs ≤ maxPositionAbs)) .outOfBounds
    let pnlU ← i128? (su.pnl.toInt + tp.toInt)
    let pnlL ← i128? (sl.pnl.toInt - tp.toInt)
    let au' := { su with pos := posU, pnl := pnlU }
    let al' := { sl with pos := posL, pnl := pnlL }
    let okU ← marginOkF o bps au'
    let okL ← marginOkF o bps al'
    need (okU && okL) .refused
    pure { e with accounts := (e.accounts.set u au').set lp al' }
  | _, _ => .error .noAccount

def liquidateF (e : FEngine) (i : Nat) (o maintBps : UInt64) : Except Err FEngine :=
  match e.accounts[i]? with
  | none => .error .noAccount
  | some a => do
    let s ← settleF o a
    let healthy ← marginOkF o maintBps s
    need (!healthy) .refused
    if 0 ≤ s.pnl.toInt then
      pure { e with accounts := e.accounts.set i { s with pos := 0 } }
    else do
      let owed ← u128? (-s.pnl.toInt).toNat
      let pay ← u128? (min s.capital.toNat owed.toNat)
      let lossAccum ← u128? (e.lossAccum.toNat + (owed.toNat - pay.toNat))
      let capital ← u128? (s.capital.toNat - pay.toNat)
      pure { e with lossAccum := lossAccum,
                    accounts := e.accounts.set i { capital := capital, pnl := 0, pos := 0, entry := o } }

/-! ## Refinement: a bounded step that succeeds is the unbounded step -/

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Except Err α) = .ok b) : a = b := by cases h; rfl

theorem markPnlF_ok {p : I128} {en o : UInt64} {v : I128} (h : markPnlF p en o = .ok v) :
    v.toInt = markPnl p.toInt en.toNat o.toNat := by
  unfold markPnlF at h
  obtain ⟨prod, h1, h2⟩ := bind_ok h
  rw [i128?_ok h2, i128?_ok h1]; rfl

theorem settleF_ok {o : UInt64} {a a' : FAccount} (h : settleF o a = .ok a') :
    a'.abs = settle o.toNat a.abs ∧ o.toNat ≤ maxOraclePrice := by
  unfold settleF at h
  obtain ⟨_, h0, h⟩ := bind_ok h
  obtain ⟨m, h1, h⟩ := bind_ok h
  obtain ⟨pnl, h2, h⟩ := bind_ok h
  have := pure_ok h; subst this
  refine ⟨?_, by simpa using need_ok h0⟩
  simp [FAccount.abs, settle, i128?_ok h2, markPnlF_ok h1]

theorem equityF_ok {o : UInt64} {a : FAccount} {v : I128} (h : equityF o a = .ok v) :
    v.toInt = equityAt o.toNat a.abs := by
  unfold equityF at h
  obtain ⟨m, h1, h⟩ := bind_ok h
  rw [i128?_ok h, markPnlF_ok h1]; rfl

theorem marginOkF_ok {o bps : UInt64} {a : FAccount} {b : Bool} (h : marginOkF o bps a = .ok b) :
    b = marginOk o.toNat bps.toNat a.abs := by
  unfold marginOkF at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨eq, h1, h⟩ := bind_ok h
  obtain ⟨l, h2, h⟩ := bind_ok h
  obtain ⟨r, h3, h⟩ := bind_ok h
  have := pure_ok h; subst this
  rw [u128?_ok h2, u128?_ok h3, equityF_ok h1]; rfl

theorem depositF_refines {e e' : FEngine} {i : Nat} {amt : U128} (h : depositF e i amt = .ok e') :
    deposit e.abs i amt.toNat = some e'.abs := by
  unfold depositF at h; split at h
  · cases h
  · rename_i a ha
    obtain ⟨v, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨c, h2, h⟩ := bind_ok h
    have := pure_ok h; subst this
    unfold deposit; rw [abs_get, ha]
    simp [FEngine.abs, FAccount.abs, List.map_set, u128?_ok h1, u128?_ok h2]

theorem withdrawF_refines {e e' : FEngine} {i : Nat} {amt : U128} {o bps : UInt64}
    (h : withdrawF e i amt o bps = .ok e') : withdraw e.abs i amt.toNat o.toNat bps.toNat = some e'.abs := by
  unfold withdrawF at h; split at h
  · cases h
  · rename_i a ha
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hle, h⟩ := bind_ok h
    obtain ⟨c, h1, h⟩ := bind_ok h
    obtain ⟨v, h2, h⟩ := bind_ok h
    obtain ⟨ok, h3, h⟩ := bind_ok h
    obtain ⟨_, h4, h⟩ := bind_ok h
    have := pure_ok h; subst this
    have hle := need_ok hle
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    have hm := marginOkF_ok h3
    rw [need_ok h4] at hm
    have ha' : ({ a with capital := c } : FAccount).abs = { a.abs with capital := a.abs.capital - amt.toNat } := by
      simp [FAccount.abs, u128?_ok h1]
    unfold withdraw; rw [abs_get, ha]
    simp only [Option.map]
    rw [ha'] at hm
    have hc : amt.toNat ≤ a.abs.capital ∧ amt.toNat ≤ e.abs.vault ∧
        marginOk o.toNat bps.toNat { a.abs with capital := a.abs.capital - amt.toNat } = true :=
      ⟨hle.1, hle.2, hm.symm⟩
    rw [ite_eq_left hc]
    simp [FEngine.abs, List.map_set, u128?_ok h2, ha']

theorem settleAtF_refines {e e' : FEngine} {i : Nat} {o : UInt64} (h : settleAtF e i o = .ok e') :
    ∃ a, e.abs.accounts[i]? = some a ∧
      e'.abs = { e.abs with accounts := e.abs.accounts.set i (settle o.toNat a) } := by
  unfold settleAtF at h; split at h
  · cases h
  · rename_i a ha
    obtain ⟨s, h1, h⟩ := bind_ok h
    have := pure_ok h; subst this
    refine ⟨a.abs, by rw [abs_get, ha]; rfl, ?_⟩
    simp [FEngine.abs, List.map_set, (settleF_ok h1).1]

theorem tradeF_refines {e e' : FEngine} {u lp : Nat} {size : I128} {exec o bps : UInt64}
    (h : tradeF e u lp size exec o bps = .ok e') :
    trade e.abs u lp size.toInt exec.toNat o.toNat bps.toNat = some e'.abs := by
  unfold tradeF at h; split at h
  · rename_i au al hu hl
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hne, h⟩ := bind_ok h
    obtain ⟨su, hsu, h⟩ := bind_ok h
    obtain ⟨sl, hsl, h⟩ := bind_ok h
    obtain ⟨prod, hp, h⟩ := bind_ok h
    obtain ⟨tp, htp, h⟩ := bind_ok h
    obtain ⟨posU, hpu, h⟩ := bind_ok h
    obtain ⟨posL, hpl, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pnlU, hnu, h⟩ := bind_ok h
    obtain ⟨pnlL, hnl, h⟩ := bind_ok h
    obtain ⟨okU, hmu, h⟩ := bind_ok h
    obtain ⟨okL, hml, h⟩ := bind_ok h
    obtain ⟨_, hok, h⟩ := bind_ok h
    have := pure_ok h; subst this
    have hne : u ≠ lp := by simpa using need_ok hne
    have hok := need_ok hok
    simp only [Bool.and_eq_true] at hok
    have htp' : tp.toInt = (((o.toNat : Int) - (exec.toNat : Int)) * size.toInt).tdiv scale := by
      rw [i128?_ok htp, i128?_ok hp]
    have eu : ({ su with pos := posU, pnl := pnlU } : FAccount).abs =
        { settle o.toNat au.abs with pos := au.abs.pos + size.toInt, pnl := (settle o.toNat au.abs).pnl + tp.toInt } := by
      rw [← (settleF_ok hsu).1]
      simp [FAccount.abs, i128?_ok hpu, i128?_ok hnu]
    have el : ({ sl with pos := posL, pnl := pnlL } : FAccount).abs =
        { settle o.toNat al.abs with pos := al.abs.pos - size.toInt, pnl := (settle o.toNat al.abs).pnl - tp.toInt } := by
      rw [← (settleF_ok hsl).1]
      simp [FAccount.abs, i128?_ok hpl, i128?_ok hnl]
    have mu := marginOkF_ok hmu
    have ml := marginOkF_ok hml
    rw [hok.1, eu, htp'] at mu
    rw [hok.2, el, htp'] at ml
    rw [htp'] at eu el
    unfold trade; rw [abs_get, abs_get, hu, hl]
    simp only [Option.map]
    rw [ite_eq_left ⟨hne, mu.symm, ml.symm⟩]
    simp [FEngine.abs, List.map_set, eu, el]
  · cases h

theorem liquidateF_refines {e e' : FEngine} {i : Nat} {o m : UInt64} (h : liquidateF e i o m = .ok e') :
    liquidate e.abs i o.toNat m.toNat = some e'.abs := by
  unfold liquidateF at h; split at h
  · cases h
  · rename_i a ha
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨healthy, hm, h⟩ := bind_ok h
    obtain ⟨_, hn, h⟩ := bind_ok h
    have hs' := (settleF_ok hs).1
    have hm' := marginOkF_ok hm
    have hn := need_ok hn
    rw [hs'] at hm'
    have hbad : ¬ (marginOk o.toNat m.toNat (settle o.toNat a.abs) = true) := by
      rw [← hm']; simpa using hn
    have hpnl : (settle o.toNat a.abs).pnl = s.pnl.toInt := by rw [← hs']; rfl
    have hcap : (settle o.toNat a.abs).capital = s.capital.toNat := by rw [← hs']; rfl
    unfold liquidate; rw [abs_get, ha]
    simp only [Option.map]
    rw [ite_eq_right hbad]
    split at h
    · rename_i hp
      have := pure_ok h; subst this
      rw [ite_eq_left (by rw [hpnl]; exact hp)]
      have hacc : ({ s with pos := 0 } : FAccount).abs = { settle o.toNat a.abs with pos := 0 } := by
        rw [← hs']; simp [FAccount.abs]
      simp only [FEngine.abs, List.map_set, hacc]
    · rename_i hp
      obtain ⟨owed, ho, h⟩ := bind_ok h
      obtain ⟨pay, hpay, h⟩ := bind_ok h
      obtain ⟨la, hla, h⟩ := bind_ok h
      obtain ⟨cap, hc, h⟩ := bind_ok h
      have := pure_ok h; subst this
      rw [ite_eq_right (by rw [hpnl]; exact hp)]
      simp only [hpnl, hcap]
      have hacc : ({ capital := cap, pnl := 0, pos := 0, entry := o } : FAccount).abs =
          { capital := s.capital.toNat - min s.capital.toNat (-s.pnl.toInt).toNat, pnl := 0, pos := 0,
            entry := o.toNat } := by
        simp [FAccount.abs, u128?_ok hc, u128?_ok hpay, u128?_ok ho]
      simp only [FEngine.abs, List.map_set, hacc, u128?_ok hla, u128?_ok hpay, u128?_ok ho]

/-! ## What carries over

Because a successful bounded step is an unbounded step, every theorem of `Soon/Engine.lean` about that step
holds for the bounded engine, on the numbers it stands for. -/

theorem depositF_inv {e e' : FEngine} {i : Nat} {amt : U128} {o : Nat} (h : depositF e i amt = .ok e')
    (hi : Inv o e.abs) : Inv o e'.abs := deposit_inv (depositF_refines h) hi

theorem withdrawF_inv {e e' : FEngine} {i : Nat} {amt : U128} {o' bps : UInt64} {o : Nat}
    (h : withdrawF e i amt o' bps = .ok e') (hi : Inv o e.abs) : Inv o e'.abs :=
  withdraw_inv (withdrawF_refines h) hi

theorem settleAtF_inv {e e' : FEngine} {i : Nat} {o : UInt64} (h : settleAtF e i o = .ok e')
    (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs := by
  obtain ⟨a, ha, he⟩ := settleAtF_refines h
  rw [he]; exact settle_inv ha hi

theorem tradeF_inv {e e' : FEngine} {u lp : Nat} {size : I128} {exec o bps : UInt64}
    (h : tradeF e u lp size exec o bps = .ok e') (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs :=
  trade_inv (tradeF_refines h) hi

theorem liquidateF_inv {e e' : FEngine} {i : Nat} {o m : UInt64} (h : liquidateF e i o m = .ok e')
    (hi : Inv o.toNat e.abs) : Inv o.toNat e'.abs := liquidate_inv (liquidateF_refines h) hi

/-- A bounded withdrawal never pays out more than the account's own capital. -/
theorem withdrawF_le_capital {e e' : FEngine} {i : Nat} {amt : U128} {o bps : UInt64}
    (h : withdrawF e i amt o bps = .ok e') :
    ∃ a, e.accounts[i]? = some a ∧ amt.toNat ≤ a.capital.toNat ∧ e'.vault.toNat + amt.toNat = e.vault.toNat := by
  obtain ⟨a, ha, hle, hv⟩ := withdraw_le_capital (withdrawF_refines h)
  rw [abs_get] at ha
  cases hf : e.accounts[i]? with
  | none => rw [hf] at ha; cases ha
  | some fa => rw [hf] at ha; cases ha; exact ⟨fa, rfl, hle, hv⟩

/-- A bounded deposit never takes the vault past `MAX_VAULT_TVL`. -/
theorem depositF_vault_le {e e' : FEngine} {i : Nat} {amt : U128} (h : depositF e i amt = .ok e') :
    e'.vault.toNat ≤ maxVaultTvl := by
  unfold depositF at h; split at h
  · cases h
  · obtain ⟨v, _, h⟩ := bind_ok h
    obtain ⟨_, hb, h⟩ := bind_ok h
    obtain ⟨c, _, h⟩ := bind_ok h
    have := pure_ok h; subst this
    simpa using need_ok hb

/-! ## A failed operation changes nothing

An operation returns either a new engine or an error, never both: there is no partly updated state to roll
back. `step` is how a caller applies one: on an error the engine it holds is the engine it had. -/

/-- Apply an operation: the new engine if it succeeded, the old one unchanged if it failed. -/
def step (op : FEngine → Except Err FEngine) (e : FEngine) : FEngine :=
  match op e with
  | .ok e' => e'
  | .error _ => e

theorem step_error {op : FEngine → Except Err FEngine} {e : FEngine} {err : Err} (h : op e = .error err) :
    step op e = e := by
  simp [step, h]

theorem step_ok {op : FEngine → Except Err FEngine} {e e' : FEngine} (h : op e = .ok e') : step op e = e' := by
  simp [step, h]

/-! ## Overflow is reachable, and is an error

The checks are not vacuous: a deposit that would pass `u128` is refused as an overflow, and one that would
pass `MAX_VAULT_TVL` as out of bounds. -/

theorem u128?_overflow {n : Nat} (h : 2 ^ 128 ≤ n) : u128? n = .error .overflow := by
  unfold u128?; rw [ite_eq_right (by omega)]

theorem i128?_overflow {x : Int} (h : x < -(2 ^ 127) ∨ 2 ^ 127 ≤ x) : i128? x = .error .overflow := by
  unfold i128?; rw [ite_eq_right (by omega)]

/-- The exact condition under which a checked value is stored. -/
theorem u128?_iff (n : Nat) : (∃ v, u128? n = .ok v) ↔ n < 2 ^ 128 := by
  unfold u128?; constructor
  · rintro ⟨v, h⟩; split at h
    · assumption
    · cases h
  · intro h; exact ⟨_, ite_eq_left h⟩

theorem i128?_iff (x : Int) : (∃ v, i128? x = .ok v) ↔ -(2 ^ 127) ≤ x ∧ x < 2 ^ 127 := by
  unfold i128?; constructor
  · rintro ⟨v, h⟩; split at h
    · assumption
    · cases h
  · intro h; exact ⟨_, ite_eq_left h⟩

end Soon.Fixed
