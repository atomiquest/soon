import Soon.Engine

/-!
# One market's engine: seating, closing and paying out

What the SOON index game (`Soon/RumorGame.lean`, `Soon/Court.lean`) does to a market's engine besides
trading. These pieces were written for the heat game in `Soon/Lite.lean` and `Soon/Game.lean`, which are
deleted; every definition and proof here is as it was there, and only the comments name a price where they
named heat.

- `freshEngine`, `addAccount`: a new engine holding the house LP (account 0), and a new account for a player.
- `closeAt`, `closeAll`: close one position, or every position, at a price.
- `realize`: turn a flat account's profit into capital.
- `takeOver`: the house LP takes over an account's position.
- `payout`, `paysFrom`, `payAll`, `total`: what closed accounts are paid, and paying it into wallets.
- `playersNet`: what the players hold in total.

None of this is from Percolator; each doc comment says how it differs.
-/

namespace Soon.Table

open Soon

/-! ## Play-money amounts -/


/-- 10,000 play USDC, 6 decimals. -/
def startBalance : Nat := 10000 * 1000000
def spotterBonus : Nat := 250 * 1000000
/-- The house LP's capital at each table. -/
def lpSeed : Nat := 1000000 * 1000000

/-! ## A new engine and a new account -/

/-- A fresh engine holding only the house LP. -/
def freshEngine : Engine := ⟨lpSeed, 0, 0, [⟨lpSeed, 0, 0, 0⟩]⟩

/-- A fresh market's engine balances at every price: the vault holds exactly the LP's capital. -/
theorem freshEngine_inv (o : Nat) : Inv o freshEngine := by
  simp [Inv, freshEngine, sumOf, equityAt, markPnl]

/-- A new engine account holding `amt`. -/
def addAccount (e : Engine) (amt : Nat) : Engine :=
  { e with vault := e.vault + amt, accounts := e.accounts ++ [⟨amt, 0, 0, 0⟩] }

/-- Seating a new player keeps the engine's balance sheet exact. -/
theorem addAccount_inv {e : Engine} {o : Nat} (amt : Nat) (h : Inv o e) : Inv o (addAccount e amt) := by
  simp only [Inv, addAccount, sumOf] at h ⊢
  simp [List.sum_append, equityAt, markPnl]; omega

theorem deposit_vault {e e' : Engine} {i amt : Nat} (h : deposit e i amt = some e') :
    e'.vault = e.vault + amt := by
  unfold deposit at h; split at h <;> cases h; rfl

/-- What the players hold in total in an engine whose house LP is account `lp`: the opposite of the house. -/
def playersNet (e : Engine) (lp : Nat) : Int := -((e.accounts[lp]?.map (·.pos)).getD 0)

/-! ## Closing a position at a price -/

/-- Close an account's position at price `o`: realize the mark, drop the position, pay a loss from capital
and write off what capital cannot cover.

Not from Percolator. It is the close-out the engine's `liquidate` does, without the test that the account is
under maintenance margin: when a market has ended every position is closed, healthy or not. Like `liquidate`
it needs no counterparty; the LP's own position is closed the same way, at the same price. -/
def closeAt (e : Engine) (i o : Nat) : Option Engine :=
  match e.accounts[i]? with
  | none => none
  | some a =>
    let s := settle o a
    if 0 ≤ s.pnl then
      some { e with accounts := e.accounts.set i { s with pos := 0 } }
    else
      let owed := (-s.pnl).toNat
      let pay := min s.capital owed
      some { e with lossAccum := e.lossAccum + (owed - pay),
                    accounts := e.accounts.set i { capital := s.capital - pay, pnl := 0, pos := 0, entry := o } }

/-- Closing a position keeps the balance sheet exact. -/
theorem closeAt_inv {e e' : Engine} {i o : Nat} (h : closeAt e i o = some e') (hi : Inv o e) : Inv o e' := by
  unfold closeAt at h; split at h
  · cases h
  · rename_i a ha; simp only at h; split at h
    · cases h
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ ha]
      simp [equityAt, settle, markPnl] at hi ⊢; omega
    · rename_i hneg; cases h
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ ha]
      simp [equityAt, settle, markPnl] at hi hneg ⊢; omega

/-- After closing, the account holds no position and owes nothing, so its value no longer depends on the price. -/
theorem closeAt_flat {e e' : Engine} {i o : Nat} (h : closeAt e i o = some e') :
    ∃ a, e'.accounts[i]? = some a ∧ a.pos = 0 ∧ 0 ≤ a.pnl ∧ ∀ o', equityAt o' a = a.capital + a.pnl := by
  unfold closeAt at h; split at h
  · cases h
  · rename_i a ha
    have hlt : i < e.accounts.length := by
      rcases Nat.lt_or_ge i e.accounts.length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at ha; cases ha
    simp only at h; split at h
    · rename_i hp; cases h
      exact ⟨{ settle o a with pos := 0 }, List.getElem?_set_self hlt, rfl, hp, fun o' => by simp [equityAt, markPnl]⟩
    · cases h
      exact ⟨_, List.getElem?_set_self hlt, rfl, Int.le_refl 0, fun o' => by simp [equityAt, markPnl]⟩

theorem closeAt_vault {e e' : Engine} {i o : Nat} (h : closeAt e i o = some e') : e'.vault = e.vault := by
  unfold closeAt at h; split at h
  · cases h
  · simp only at h; split at h <;> cases h <;> rfl

/-- Close engine accounts `0 .. n-1` at price `o`. -/
def closeAll (e : Engine) (o : Nat) : Nat → Option Engine
  | 0 => some e
  | n + 1 => (closeAll e o n).bind (fun e' => closeAt e' n o)

theorem closeAll_vault {e : Engine} {o : Nat} : ∀ {n : Nat} {e' : Engine},
    closeAll e o n = some e' → e'.vault = e.vault
  | 0, e', h => by simp [closeAll] at h; subst h; rfl
  | n + 1, e', h => by
    simp only [closeAll] at h
    obtain ⟨e1, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [closeAt_vault h, closeAll_vault hd]

/-- Closing every position keeps the engine's balance sheet exact at the closing price. -/
theorem closeAll_inv {e : Engine} {o : Nat} (hi : Inv o e) : ∀ {n : Nat} {e' : Engine},
    closeAll e o n = some e' → Inv o e'
  | 0, e', h => by simp [closeAll] at h; subst h; exact hi
  | n + 1, e', h => by
    simp only [closeAll] at h
    obtain ⟨e1, hd, h⟩ := Option.bind_eq_some_iff.mp h
    exact closeAt_inv h (closeAll_inv hi hd)

/-! ## Realizing profit -/

/-- Turn a flat account's profit into capital, so it can be withdrawn. Only for an account with no position
and no debt. The account's worth does not change; only which column it sits in.

Not from Percolator, which releases profit gradually (warmup, not ported). In a play-money game a closed
position's profit is the player's at once. -/
def realize (e : Engine) (i : Nat) : Option Engine :=
  match e.accounts[i]? with
  | none => none
  | some a =>
    if a.pos = 0 ∧ 0 ≤ a.pnl then
      some { e with accounts := e.accounts.set i { a with capital := a.capital + a.pnl.toNat, pnl := 0 } }
    else none

theorem realize_vault {e e' : Engine} {i : Nat} (h : realize e i = some e') : e'.vault = e.vault := by
  unfold realize at h; split at h
  · cases h
  · split at h <;> cases h; rfl

/-- Realizing a flat account's profit keeps the engine's balance sheet exact, at any price. -/
theorem realize_inv {e e' : Engine} {i o : Nat} (h : realize e i = some e') (hi : Inv o e) : Inv o e' := by
  unfold realize at h; split at h
  · cases h
  · rename_i a ha; split at h
    · rename_i hc; cases h
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ ha]
      simp [equityAt, markPnl, hc.1] at hi ⊢; omega
    · cases h

/-! ## The house takes over a position -/

/-- The house LP takes over account `i`'s whole position at price `o`. Both are settled to `o` first, so no
PnL changes hands: the position just moves. Net open interest stays zero.

Not from Percolator, whose liquidation closes the position at the oracle with no counterparty and relies on
loss socialization, which is not ported. Here the house is always the other side, so it keeps the risk. -/
def takeOver (e : Engine) (i lp o : Nat) : Option Engine :=
  match e.accounts[i]?, e.accounts[lp]? with
  | some a, some l =>
    if i ≠ lp then
      some { e with accounts :=
        (e.accounts.set i { settle o a with pos := 0 }).set lp { settle o l with pos := l.pos + a.pos } }
    else none
  | _, _ => none

theorem takeOver_vault {e e' : Engine} {i lp o : Nat} (h : takeOver e i lp o = some e') :
    e'.vault = e.vault := by
  unfold takeOver at h; split at h
  · split at h <;> cases h; rfl
  · cases h

/-- A takeover keeps the engine's balance sheet exact: the position moves, no value does. -/
theorem takeOver_inv {e e' : Engine} {i lp o : Nat} (h : takeOver e i lp o = some e') (hi : Inv o e) :
    Inv o e' := by
  unfold takeOver at h; split at h
  · rename_i a l ha hl; split at h
    · rename_i hne; cases h
      have hl' : (e.accounts.set i { settle o a with pos := 0 })[lp]? = some l := by
        rw [List.getElem?_set_ne hne]; exact hl
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ ha]
      simp [equityAt, settle, markPnl_self] at hi ⊢; omega
    · cases h
  · cases h

/-- A takeover keeps net open interest: the house holds exactly what the seat held. -/
theorem takeOver_netPos {e e' : Engine} {i lp o : Nat} (h : takeOver e i lp o = some e') :
    netPos e' = netPos e := by
  unfold takeOver at h; split at h
  · rename_i a l ha hl; split at h
    · rename_i hne; cases h
      have hl' : (e.accounts.set i { settle o a with pos := 0 })[lp]? = some l := by
        rw [List.getElem?_set_ne hne]; exact hl
      simp only [netPos]
      rw [sumOf_set _ _ _ _ _ hl', sumOf_set _ _ _ _ _ ha]
      simp; omega
    · cases h
  · cases h

/-! ## Paying out -/

/-- What a closed account is paid: its capital and its profit. -/
def payout (a : Account) : Nat := a.capital + a.pnl.toNat

/-- **A closed account is paid exactly what it was worth.** Once an account holds no position and owes
nothing, its payout equals its equity, at any price. -/
theorem payout_eq_equity {a : Account} (hp : a.pos = 0) (hn : 0 ≤ a.pnl) (o : Nat) :
    (payout a : Int) = equityAt o a := by
  simp [payout, equityAt, markPnl, hp]; omega

/-- Pair each seat's player with the payout of their account. -/
def paysFrom : List Account → List Nat → List (Nat × Nat)
  | a :: as, p :: ps => (p, payout a) :: paysFrom as ps
  | _, _ => []

/-- Credit each payment to its player's wallet. -/
def payAll : List Nat → List (Nat × Nat) → Option (List Nat)
  | ws, [] => some ws
  | ws, (p, amt) :: rest =>
    match ws[p]? with
    | none => none
    | some w => payAll (ws.set p (w + amt)) rest

def total (ps : List (Nat × Nat)) : Nat := (ps.map (·.2)).sum

def settledEngine : Engine := ⟨0, 0, 0, []⟩

theorem sum_set {l : List Nat} : ∀ {i : Nat} {b : Nat} (a : Nat), l[i]? = some b →
    (l.set i a).sum + b = l.sum + a := by
  induction l with
  | nil => intro i b a h; simp at h
  | cons x l ih =>
    intro i b a h
    cases i with
    | zero => simp at h; subst h; simp; omega
    | succ i => have := ih a (by simpa using h); simp; omega

theorem payAll_sum : ∀ {ps : List (Nat × Nat)} {ws ws' : List Nat},
    payAll ws ps = some ws' → ws'.sum = ws.sum + total ps
  | [], ws, ws', h => by simp [payAll] at h; subst h; simp [total]
  | (p, amt) :: rest, ws, ws', h => by
    simp only [payAll] at h; split at h
    · cases h
    · rename_i w hw
      have h1 := payAll_sum h
      have h2 := sum_set (w + amt) hw
      simp [total] at h1 ⊢; omega

theorem sum_replicate (n s : Nat) : (List.replicate n s).sum = n * s := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

end Soon.Table
