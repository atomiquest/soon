/-!
# S👀N risk engine: a Lean model of Percolator's core accounting

A port of the core of Anatoly Yakovenko's Percolator risk engine (Rust, Apache-2.0,
https://github.com/aeyakovenko/percolator) to Lean 4, with the oracle price replaced by a rumor's heat index.

Like Percolator, the engine moves no tokens: a wrapper program does the transfers and calls in. It keeps
Percolator's variation-margin design: `entry` is the last mark at which an account was settled, not a trade
entry price, so a position opened against one LP can be closed against another.

What is here: deposit, withdraw, mark-to-oracle settlement, trades against an LP, liquidation at the oracle
with losses written off to `lossAccum`. Each is proven to keep the balance sheet (`Inv`) exact.

What is NOT here yet (all present in Percolator): funding, PnL warmup, ADL/socialization, the keeper crank,
fees and the insurance waterfall, risk-reduction mode, 128-bit overflow bounds. See README.
-/

namespace Soon

/-- Prices (heat points) and position sizes are 1e6 fixed point, as in Percolator. -/
def scale : Int := 1000000

structure Account where
  /-- Deposited capital. Only ever reduced by the account's own withdrawals and realized losses. -/
  capital : Nat
  /-- Realized PnL, positive or negative. -/
  pnl : Int
  /-- Position size: positive long, negative short. -/
  pos : Int
  /-- Last heat mark at which this position was settled. -/
  entry : Nat
deriving Repr, DecidableEq

structure Engine where
  /-- Tokens the wrapper holds in the vault. -/
  vault : Nat
  insurance : Nat
  /-- Losses written off after a liquidated account ran out of capital. -/
  lossAccum : Nat
  accounts : List Account
deriving Repr

/-- Percolator's `mark_pnl_for_position`: `(oracle - entry) * pos / 1e6`, truncated toward zero. -/
def markPnl (pos : Int) (entry oracle : Nat) : Int :=
  (((oracle : Int) - (entry : Int)) * pos).tdiv scale

/-- What an account is worth at heat `o`: capital, realized PnL and the unsettled mark. -/
def equityAt (o : Nat) (a : Account) : Int := a.capital + a.pnl + markPnl a.pos a.entry o

def sumOf (f : Account → Int) (l : List Account) : Int := (l.map f).sum

/-- The balance sheet at heat `o`: what the vault holds, plus what was written off, is exactly what the
accounts are worth plus insurance. Percolator's `check_conservation`, without its rounding slack. -/
def Inv (o : Nat) (e : Engine) : Prop :=
  (e.vault : Int) + e.lossAccum = sumOf (equityAt o) e.accounts + e.insurance

/-- Net open interest: zero when every long has a short. -/
def netPos (e : Engine) : Int := sumOf (·.pos) e.accounts

/-- Margin check at heat `o`: equity covers `bps` of the position's notional. -/
def marginOk (o bps : Nat) (a : Account) : Bool :=
  decide (a.pos.natAbs * o * bps ≤ (equityAt o a).toNat * 10000 * 1000000) && decide (0 ≤ equityAt o a)

/-- Percolator's `settle_mark_to_oracle`: realize the mark into `pnl` and reset `entry`. -/
def settle (o : Nat) (a : Account) : Account :=
  { a with pnl := a.pnl + markPnl a.pos a.entry o, entry := o }

def deposit (e : Engine) (i amt : Nat) : Option Engine :=
  match e.accounts[i]? with
  | none => none
  | some a => some { e with vault := e.vault + amt,
                            accounts := e.accounts.set i { a with capital := a.capital + amt } }

/-- Withdraw capital only (never PnL), and only if the account stays above initial margin. -/
def withdraw (e : Engine) (i amt o bps : Nat) : Option Engine :=
  match e.accounts[i]? with
  | none => none
  | some a =>
    let a' := { a with capital := a.capital - amt }
    if amt ≤ a.capital ∧ amt ≤ e.vault ∧ marginOk o bps a' = true then
      some { e with vault := e.vault - amt, accounts := e.accounts.set i a' }
    else none

/-- Percolator's `execute_trade`, without funding and fees: the user takes `size` from LP `lp` at price
`exec`. Both sides are settled to the oracle first; trade PnL is execution against oracle and is zero-sum. -/
def trade (e : Engine) (u lp : Nat) (size : Int) (exec o bps : Nat) : Option Engine :=
  match e.accounts[u]?, e.accounts[lp]? with
  | some au, some al =>
    let tp := (((o : Int) - (exec : Int)) * size).tdiv scale
    let au' := { settle o au with pos := au.pos + size, pnl := (settle o au).pnl + tp }
    let al' := { settle o al with pos := al.pos - size, pnl := (settle o al).pnl - tp }
    if u ≠ lp ∧ marginOk o bps au' = true ∧ marginOk o bps al' = true then
      some { e with accounts := (e.accounts.set u au').set lp al' }
    else none
  | _, _ => none

/-- Percolator's liquidation at the oracle: close the account's own position at heat `o` (no counterparty
needed), pay its loss from its capital, and write off what capital cannot cover. -/
def liquidate (e : Engine) (i o maintBps : Nat) : Option Engine :=
  match e.accounts[i]? with
  | none => none
  | some a =>
    let s := settle o a
    if marginOk o maintBps s = true then none
    else if 0 ≤ s.pnl then
      some { e with accounts := e.accounts.set i { s with pos := 0 } }
    else
      let owed := (-s.pnl).toNat
      let pay := min s.capital owed
      some { e with lossAccum := e.lossAccum + (owed - pay),
                    accounts := e.accounts.set i { capital := s.capital - pay, pnl := 0, pos := 0, entry := o } }

/-! ## Proofs -/

theorem markPnl_self (p : Int) (o : Nat) : markPnl p o o = 0 := by simp [markPnl]

/-- A long and the matching short, settled from the same mark, net to exactly zero: no rounding leak. -/
theorem markPnl_zero_sum (p : Int) (e o : Nat) : markPnl p e o + markPnl (-p) e o = 0 := by
  simp [markPnl, Int.mul_neg, Int.neg_tdiv]; omega

theorem equityAt_settle (o : Nat) (a : Account) : equityAt o (settle o a) = equityAt o a := by
  simp [equityAt, settle, markPnl_self]; omega

theorem sumOf_set (f : Account → Int) : ∀ (l : List Account) (i : Nat) (b a : Account),
    l[i]? = some b → sumOf f (l.set i a) = sumOf f l - f b + f a
  | [], i, b, a, h => by simp at h
  | x :: l, 0, b, a, h => by
    simp at h; subst h; simp [sumOf]; omega
  | x :: l, i + 1, b, a, h => by
    have ih := sumOf_set f l i b a (by simpa using h)
    simp [sumOf] at ih ⊢; omega

/-- Deposits keep the balance sheet exact. -/
theorem deposit_inv {e e' : Engine} {i amt o : Nat} (h : deposit e i amt = some e') (hi : Inv o e) :
    Inv o e' := by
  unfold deposit at h; split at h
  · cases h
  · rename_i a ha; cases h
    simp only [Inv] at hi ⊢
    rw [sumOf_set _ _ _ _ _ ha]; simp [equityAt] at hi ⊢; omega

/-- Withdrawals keep the balance sheet exact. -/
theorem withdraw_inv {e e' : Engine} {i amt o o' bps : Nat} (h : withdraw e i amt o' bps = some e')
    (hi : Inv o e) : Inv o e' := by
  unfold withdraw at h; split at h
  · cases h
  · rename_i a ha; simp only at h; split at h
    · rename_i hc; cases h
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ ha]; simp [equityAt] at hi ⊢; omega
    · cases h

/-- **No one withdraws more than their own capital**, and the vault pays out exactly that amount. -/
theorem withdraw_le_capital {e e' : Engine} {i amt o bps : Nat} (h : withdraw e i amt o bps = some e') :
    ∃ a, e.accounts[i]? = some a ∧ amt ≤ a.capital ∧ e'.vault + amt = e.vault := by
  unfold withdraw at h; split at h
  · cases h
  · rename_i a ha; simp only at h; split at h
    · rename_i hc; cases h; exact ⟨a, ha, hc.1, by simp; omega⟩
    · cases h

/-- Settling one account to the oracle keeps the balance sheet at that oracle. -/
theorem settle_inv {e : Engine} {i o : Nat} {a : Account} (ha : e.accounts[i]? = some a) (hi : Inv o e) :
    Inv o { e with accounts := e.accounts.set i (settle o a) } := by
  simp only [Inv] at hi ⊢
  rw [sumOf_set _ _ _ _ _ ha, equityAt_settle]; omega

/-- Trades keep the balance sheet exact: what the user makes on execution, the LP loses. -/
theorem trade_inv {e e' : Engine} {u lp : Nat} {size : Int} {exec o bps : Nat}
    (h : trade e u lp size exec o bps = some e') (hi : Inv o e) : Inv o e' := by
  unfold trade at h; split at h
  · rename_i au al hu hl; simp only at h; split at h
    · rename_i hc; cases h
      have hne : u ≠ lp := hc.1
      have hl' : (e.accounts.set u
          { settle o au with pos := au.pos + size,
                             pnl := (settle o au).pnl + (((o : Int) - (exec : Int)) * size).tdiv scale })[lp]?
          = some al := by rw [List.getElem?_set_ne hne]; exact hl
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ hu]
      simp [equityAt, settle, markPnl_self] at hi ⊢; omega
    · cases h
  · cases h

/-- Trades keep net open interest: every long opened has its short. -/
theorem trade_netPos {e e' : Engine} {u lp : Nat} {size : Int} {exec o bps : Nat}
    (h : trade e u lp size exec o bps = some e') : netPos e' = netPos e := by
  unfold trade at h; split at h
  · rename_i au al hu hl; simp only at h; split at h
    · rename_i hc; cases h
      have hne : u ≠ lp := hc.1
      have hl' : (e.accounts.set u
          { settle o au with pos := au.pos + size,
                             pnl := (settle o au).pnl + (((o : Int) - (exec : Int)) * size).tdiv scale })[lp]?
          = some al := by rw [List.getElem?_set_ne hne]; exact hl
      simp only [netPos]
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ hu]
      simp; omega
    · cases h
  · cases h

/-- Liquidation keeps the balance sheet exact: a loss the account cannot pay is written off to `lossAccum`,
never taken silently from other accounts. -/
theorem liquidate_inv {e e' : Engine} {i o m : Nat} (h : liquidate e i o m = some e') (hi : Inv o e) :
    Inv o e' := by
  unfold liquidate at h; split at h
  · cases h
  · rename_i a ha; simp only at h; split at h
    · cases h
    · split at h
      · cases h
        simp only [Inv] at hi ⊢
        rw [sumOf_set _ _ _ _ _ ha]
        simp [equityAt, settle, markPnl] at hi ⊢; omega
      · rename_i hneg; cases h
        simp only [Inv] at hi ⊢
        rw [sumOf_set _ _ _ _ _ ha]
        simp [equityAt, settle, markPnl] at hi hneg ⊢; omega

/-- After liquidation the account holds no position and owes nothing. -/
theorem liquidate_flat {e e' : Engine} {i o m : Nat} (h : liquidate e i o m = some e') :
    ∃ a, e'.accounts[i]? = some a ∧ a.pos = 0 ∧ 0 ≤ a.pnl := by
  unfold liquidate at h; split at h
  · cases h
  · rename_i a ha
    have hlt : i < e.accounts.length := by
      rcases Nat.lt_or_ge i e.accounts.length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at ha; cases ha
    simp only at h; split at h
    · cases h
    · split at h
      · rename_i hp; cases h
        exact ⟨{ settle o a with pos := 0 }, List.getElem?_set_self hlt, rfl, hp⟩
      · cases h
        exact ⟨_, List.getElem?_set_self hlt, rfl, Int.le_refl 0⟩

end Soon
