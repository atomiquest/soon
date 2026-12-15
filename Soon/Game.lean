import Soon.Lite

/-!
# S👀N lite: the whole game

`Soon/Lite.lean` states the rules for one market and one engine. The game has many markets and one balance per
player. This file puts them together:

- Every player has a **wallet** of free play money.
- Every market is a **table**: the market's readings plus an engine of its own. Account 0 of that engine is
  the house LP; each player who joins gets the next account (a **seat**).
- A player moves money from the wallet into a table to trade there, and can lose at most what they moved in
  (isolated margin). When the market closes every position is closed at the last heat and every player is
  paid what their account is worth, back into the wallet.
- The house is the mint. Play money is created for a new player, a spotter bonus and each table's LP, and
  what the LP ends up with is burned when the table closes.

What is proven: every operation keeps `Conserved` (wallets + table vaults + burned = minted, exactly), and the
operations on a table's engine are the ones already proven to keep the engine's balance sheet (`Inv`). What a
player is paid at the close is exactly what their account was worth at the last heat.

Not from Percolator: this is the game's bookkeeping around the engine.
-/

namespace Soon.Game

open Soon Soon.Lite

/-- 10,000 play USDC, 6 decimals. -/
def startBalance : Nat := 10000 * 1000000
def spotterBonus : Nat := 250 * 1000000
/-- The house LP's capital at each table. -/
def lpSeed : Nat := 1000000 * 1000000

/-- One market and its own engine. `seats[j]` is the player who holds engine account `j + 1`. -/
structure Table where
  market : Market
  engine : Engine
  seats : List Nat
  settled : Bool
deriving Repr

structure Game where
  wallets : List Nat
  tables : List Table
  /-- All play money ever created, and all ever destroyed. -/
  minted : Nat
  burned : Nat
deriving Repr

def vaults (ts : List Table) : Nat := (ts.map (·.engine.vault)).sum

/-- No play money appears or disappears unaccounted for. -/
def Conserved (g : Game) : Prop := g.wallets.sum + vaults g.tables + g.burned = g.minted

def empty : Game := ⟨[], [], 0, 0⟩

/-- The engine account a player holds at a table, if any. -/
def seatOf (t : Table) (p : Nat) : Option Nat := (t.seats.findIdx? (· == p)).map (· + 1)

/-- Maintenance margin is half the initial margin. -/
def maintBps (m : Market) (now : Nat) : Nat := marginBps m now / 2

/-! ## Operations -/

def addPlayer (g : Game) : Game :=
  { g with wallets := g.wallets ++ [startBalance], minted := g.minted + startBalance }

/-- A fresh engine holding only the house LP. -/
def freshEngine : Engine := ⟨lpSeed, 0, 0, [⟨lpSeed, 0, 0, 0⟩]⟩

/-- Open a table for a submitted post and pay the spotter. -/
def openTable (g : Game) (now age : Nat) (c : Counters) (spotter : Nat) : Option Game :=
  match g.wallets[spotter]? with
  | none => none
  | some w => some { g with
      wallets := g.wallets.set spotter (w + spotterBonus)
      tables := g.tables ++ [⟨openMarket now age c, freshEngine, [], false⟩]
      minted := g.minted + spotterBonus + lpSeed }

/-- A new engine account holding `amt`. -/
def addAccount (e : Engine) (amt : Nat) : Engine :=
  { e with vault := e.vault + amt, accounts := e.accounts ++ [⟨amt, 0, 0, 0⟩] }

/-- Put `amt` into a table for player `p`: into their seat, or a new seat. -/
def fundTable (t : Table) (p amt : Nat) : Option Table :=
  match seatOf t p with
  | some i => (deposit t.engine i amt).map (fun e => { t with engine := e })
  | none => some { t with engine := addAccount t.engine amt, seats := t.seats ++ [p] }

/-- Move play money from a player's wallet into an open table. -/
def fund (g : Game) (now p k amt : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    if amt ≤ w ∧ t.settled = false ∧ isOpen t.market now = true then
      (fundTable t p amt).map (fun t' =>
        { g with wallets := g.wallets.set p (w - amt), tables := g.tables.set k t' })
    else none
  | _, _ => none

/-- Take free capital back out of a table, if the seat stays above initial margin. -/
def defund (g : Game) (now p k amt : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    match seatOf t p with
    | none => none
    | some i =>
      if t.settled = false then
        (withdraw t.engine i amt (heatAt t.market now) (marginBps t.market now)).map (fun e =>
          { g with wallets := g.wallets.set p (w + amt), tables := g.tables.set k { t with engine := e } })
      else none
  | _, _ => none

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

/-- A player with no open position takes everything they have at a table back to their wallet: any loss is
paid from the seat first, any profit is added, and the whole balance leaves the table. -/
def cashOut (g : Game) (now p k : Nat) : Option Game :=
  match g.wallets[p]?, g.tables[k]? with
  | some w, some t =>
    match seatOf t p with
    | none => none
    | some i =>
      match t.engine.accounts[i]? with
      | none => none
      | some a =>
        let o := heatAt t.market now
        if t.settled = false ∧ a.pos = 0 then
          match (closeAt t.engine i o).bind (realize · i) with
          | none => none
          | some e2 =>
            match e2.accounts[i]? with
            | none => none
            | some a2 =>
              (withdraw e2 i a2.capital o (marginBps t.market now)).map (fun e3 =>
                { g with wallets := g.wallets.set p (w + a2.capital),
                         tables := g.tables.set k { t with engine := e3 } })
        else none
  | _, _ => none

/-- A player trades against the house at a table. -/
def tradeG (g : Game) (now p k : Nat) (size : Int) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match seatOf t p with
    | none => none
    | some i =>
      if t.settled = false then
        (tradeAt t.engine t.market now i 0 size).map (fun e =>
          { g with tables := g.tables.set k { t with engine := e } })
      else none

/-- Store a new reading of a table's post. -/
def recordG (g : Game) (now k : Nat) (c : Counters) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    if t.settled = false then
      (record t.market now c).map (fun m => { g with tables := g.tables.set k { t with market := m } })
    else none

/-- The house LP takes over account `i`'s whole position at heat `o`. Both are settled to `o` first, so no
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

/-- Liquidate a player's seat (engine account `i`, never the LP) if it is under maintenance margin: the house
takes over the position, then the loss is paid from the seat's capital and any rest is written off. -/
def liquidateG (g : Game) (now k i : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    match t.engine.accounts[i]? with
    | none => none
    | some a =>
      let o := heatAt t.market now
      if t.settled = false ∧ isOpen t.market now = true ∧ i ≠ 0 ∧
          marginOk o (maintBps t.market now) (settle o a) = false then
        ((takeOver t.engine i 0 o).bind (closeAt · i o)).map (fun e =>
          { g with tables := g.tables.set k { t with engine := e } })
      else none

/-- Close engine accounts `0 .. n-1` at heat `o`. -/
def closeAll (e : Engine) (o : Nat) : Nat → Option Engine
  | 0 => some e
  | n + 1 => (closeAll e o n).bind (fun e' => closeAt e' n o)

/-- What a closed account is paid: its capital and its profit. -/
def payout (a : Account) : Nat := a.capital + a.pnl.toNat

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

/-- Settle a table at heat `o`: close every position there, pay every player what their account is worth,
and settle the difference with the mint. Refused if the table is already settled. -/
def settleTable (g : Game) (k o : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t =>
    if t.settled = false then
      match closeAll t.engine o t.engine.accounts.length with
      | none => none
      | some e =>
        let ps := paysFrom (e.accounts.drop 1) t.seats
        match payAll g.wallets ps with
        | none => none
        | some ws => some { g with
            wallets := ws
            tables := g.tables.set k { t with engine := settledEngine, settled := true }
            minted := g.minted + (total ps - e.vault)
            burned := g.burned + (e.vault - total ps) }
    else none

/-- Close a table once its market has ended: everything settles at the last heat. -/
def closeTable (g : Game) (now k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t => if isOpen t.market now = false then settleTable g k (finalHeat t.market) else none

/-- An admin removes a market at any time: everything settles at the heat right now. Players get what their
seats are worth at that moment, not what they put in. -/
def voidTable (g : Game) (now k : Nat) : Option Game :=
  match g.tables[k]? with
  | none => none
  | some t => settleTable g k (heatAt t.market now)

/-- Start a new season: everyone back to the starting balance. Only when no table holds money. -/
def seasonReset (g : Game) : Option Game :=
  if vaults g.tables = 0 then
    some ⟨List.replicate g.wallets.length startBalance, [], g.wallets.length * startBalance, 0⟩
  else none

/-- What a player is worth right now: the wallet plus the value of every seat at its table's heat. -/
def worth (g : Game) (now p : Nat) : Int :=
  (g.wallets[p]?.getD 0 : Nat) +
  (g.tables.map (fun t =>
    match seatOf t p with
    | none => (0 : Int)
    | some i => match t.engine.accounts[i]? with
      | none => 0
      | some a => max 0 (equityAt (heatAt t.market now) a))).sum

/-! ## Proofs -/

theorem sum_set {l : List Nat} : ∀ {i : Nat} {b : Nat} (a : Nat), l[i]? = some b →
    (l.set i a).sum + b = l.sum + a := by
  induction l with
  | nil => intro i b a h; simp at h
  | cons x l ih =>
    intro i b a h
    cases i with
    | zero => simp at h; subst h; simp; omega
    | succ i => have := ih a (by simpa using h); simp; omega

theorem vaults_set {ts : List Table} {k : Nat} {t : Table} (t' : Table) (h : ts[k]? = some t) :
    vaults (ts.set k t') + t.engine.vault = vaults ts + t'.engine.vault := by
  unfold vaults; rw [List.map_set]
  exact sum_set _ (by rw [List.getElem?_map, h]; rfl)

theorem vaults_append (ts : List Table) (t : Table) : vaults (ts ++ [t]) = vaults ts + t.engine.vault := by
  simp [vaults, List.sum_append]

theorem empty_conserved : Conserved empty := by simp [Conserved, empty, vaults]

theorem addPlayer_conserved {g : Game} (h : Conserved g) : Conserved (addPlayer g) := by
  simp only [Conserved, addPlayer] at h ⊢; simp [List.sum_append]; omega

theorem openTable_conserved {g g' : Game} {now age : Nat} {c : Counters} {s : Nat}
    (h : openTable g now age c s = some g') (hc : Conserved g) : Conserved g' := by
  unfold openTable at h; split at h
  · cases h
  · rename_i w hw; cases h
    simp only [Conserved] at hc ⊢
    have := sum_set (w + spotterBonus) hw
    rw [vaults_append]; simp [freshEngine]; omega

/-- A fresh table's engine balances at every heat: the vault holds exactly the LP's capital. -/
theorem freshEngine_inv (o : Nat) : Inv o freshEngine := by
  simp [Inv, freshEngine, sumOf, equityAt, markPnl]

/-- Seating a new player keeps the engine's balance sheet exact. -/
theorem addAccount_inv {e : Engine} {o : Nat} (amt : Nat) (h : Inv o e) : Inv o (addAccount e amt) := by
  simp only [Inv, addAccount, sumOf] at h ⊢
  simp [List.sum_append, equityAt, markPnl]; omega

theorem deposit_vault {e e' : Engine} {i amt : Nat} (h : deposit e i amt = some e') :
    e'.vault = e.vault + amt := by
  unfold deposit at h; split at h <;> cases h; rfl

theorem fundTable_vault {t t' : Table} {p amt : Nat} (h : fundTable t p amt = some t') :
    t'.engine.vault = t.engine.vault + amt := by
  unfold fundTable at h; split at h
  · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h; exact deposit_vault hd
  · cases h; rfl

/-- Funding a table keeps its engine's balance sheet exact, at any heat. -/
theorem fundTable_inv {t t' : Table} {p amt o : Nat} (h : fundTable t p amt = some t')
    (hi : Inv o t.engine) : Inv o t'.engine := by
  unfold fundTable at h; split at h
  · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h; exact deposit_inv hd hi
  · cases h; exact addAccount_inv amt hi

theorem fund_conserved {g g' : Game} {now p k amt : Nat} (h : fund g now p k amt = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold fund at h; split at h
  · rename_i w t hw ht; split at h
    · rename_i hcond
      obtain ⟨t', hf, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Conserved] at hc ⊢
      have h1 := sum_set (w - amt) hw
      have h2 := vaults_set t' ht
      have h3 := fundTable_vault hf
      omega
    · cases h
  · cases h

theorem defund_conserved {g g' : Game} {now p k amt : Nat} (h : defund g now p k amt = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold defund at h; split at h
  · rename_i w t hw ht; split at h
    · cases h
    · rename_i i hi; split at h
      · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a, _, _, hv⟩ := withdraw_le_capital hd
        simp only [Conserved] at hc ⊢
        have h1 := sum_set (w + amt) hw
        have h2 := vaults_set { t with engine := e } ht
        simp at h2; omega
      · cases h
  · cases h

theorem realize_vault {e e' : Engine} {i : Nat} (h : realize e i = some e') : e'.vault = e.vault := by
  unfold realize at h; split at h
  · cases h
  · split at h <;> cases h; rfl

/-- Realizing a flat account's profit keeps the engine's balance sheet exact, at any heat. -/
theorem realize_inv {e e' : Engine} {i o : Nat} (h : realize e i = some e') (hi : Inv o e) : Inv o e' := by
  unfold realize at h; split at h
  · cases h
  · rename_i a ha; split at h
    · rename_i hc; cases h
      simp only [Inv] at hi ⊢
      rw [sumOf_set _ _ _ _ _ ha]
      simp [equityAt, markPnl, hc.1] at hi ⊢; omega
    · cases h

theorem trade_vault {e e' : Engine} {u lp : Nat} {size : Int} {exec o bps : Nat}
    (h : trade e u lp size exec o bps = some e') : e'.vault = e.vault := by
  unfold trade at h; split at h
  · simp only at h; split at h <;> cases h; rfl
  · cases h

theorem closeAt_vault {e e' : Engine} {i o : Nat} (h : closeAt e i o = some e') : e'.vault = e.vault := by
  unfold closeAt at h; split at h
  · cases h
  · simp only at h; split at h <;> cases h <;> rfl

theorem cashOut_conserved {g g' : Game} {now p k : Nat} (h : cashOut g now p k = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold cashOut at h; split at h
  · rename_i w t hw ht; split at h
    · cases h
    · rename_i i hi; split at h
      · cases h
      · rename_i a ha; simp only at h; split at h
        · split at h
          · cases h
          · rename_i e2 he2; split at h
            · cases h
            · rename_i a2 ha2
              obtain ⟨e3, hd, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp he2
              obtain ⟨_, _, _, hv⟩ := withdraw_le_capital hd
              have hv1 := closeAt_vault h1
              have hv2 := realize_vault h2
              simp only [Conserved] at hc ⊢
              have s1 := sum_set (w + a2.capital) hw
              have s2 := vaults_set { t with engine := e3 } ht
              simp at s2; omega
        · cases h
  · cases h

/-- Replacing a table's engine by one with the same vault, or changing only its market, keeps the books. -/
theorem set_same_vault {g : Game} {k : Nat} {t t' : Table} (ht : g.tables[k]? = some t)
    (hv : t'.engine.vault = t.engine.vault) (hc : Conserved g) :
    Conserved { g with tables := g.tables.set k t' } := by
  simp only [Conserved] at hc ⊢
  have := vaults_set t' ht; omega

theorem tradeG_conserved {g g' : Game} {now p k : Nat} {size : Int} (h : tradeG g now p k size = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold tradeG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i i hi; split at h
      · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        refine set_same_vault ht ?_ hc
        unfold tradeAt at hd; split at hd
        · exact tradeHouse_vault hd
        · cases hd
      · cases h

theorem recordG_conserved {g g' : Game} {now k : Nat} {c : Counters} (h : recordG g now k c = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold recordG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · obtain ⟨m, hd, rfl⟩ := Option.map_eq_some_iff.mp h; exact set_same_vault ht rfl hc
    · cases h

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

theorem liquidateG_conserved {g g' : Game} {now k i : Nat} (h : liquidateG g now k i = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold liquidateG at h; split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · simp only at h; split at h
      · obtain ⟨e, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
        exact set_same_vault ht (by rw [closeAt_vault h2, takeOver_vault h1]) hc
      · cases h

theorem closeAll_vault {e : Engine} {o : Nat} : ∀ {n : Nat} {e' : Engine},
    closeAll e o n = some e' → e'.vault = e.vault
  | 0, e', h => by simp [closeAll] at h; subst h; rfl
  | n + 1, e', h => by
    simp only [closeAll] at h
    obtain ⟨e1, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [closeAt_vault h, closeAll_vault hd]

/-- Closing every position keeps the engine's balance sheet exact at the last heat. -/
theorem closeAll_inv {e : Engine} {o : Nat} (hi : Inv o e) : ∀ {n : Nat} {e' : Engine},
    closeAll e o n = some e' → Inv o e'
  | 0, e', h => by simp [closeAll] at h; subst h; exact hi
  | n + 1, e', h => by
    simp only [closeAll] at h
    obtain ⟨e1, hd, h⟩ := Option.bind_eq_some_iff.mp h
    exact closeAt_inv h (closeAll_inv hi hd)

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

theorem settleTable_conserved {g g' : Game} {k o : Nat} (h : settleTable g k o = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold settleTable at h; split at h
  · cases h
  · rename_i t ht; split at h
    · split at h
      · cases h
      · rename_i e he; simp only at h; split at h
        · cases h
        · rename_i ws hws; cases h
          simp only [Conserved] at hc ⊢
          have h1 := payAll_sum hws
          have h2 := vaults_set { t with engine := settledEngine, settled := true } ht
          have h3 := closeAll_vault he
          change _ + _ = _ + 0 at h2; omega
    · cases h

theorem closeTable_conserved {g g' : Game} {now k : Nat} (h : closeTable g now k = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold closeTable at h; split at h
  · cases h
  · split at h
    · exact settleTable_conserved h hc
    · cases h

theorem voidTable_conserved {g g' : Game} {now k : Nat} (h : voidTable g now k = some g')
    (hc : Conserved g) : Conserved g' := by
  unfold voidTable at h; split at h
  · cases h
  · exact settleTable_conserved h hc

/-- A settled table stays settled: it cannot be closed, removed or paid out a second time. -/
theorem settle_once {g : Game} {k : Nat} {t : Table} (ht : g.tables[k]? = some t) (hs : t.settled = true)
    (o : Nat) : settleTable g k o = none := by
  simp [settleTable, ht, hs]

/-- **A closed account is paid exactly what it was worth.** Once an account holds no position and owes
nothing, its payout equals its equity, at any heat. -/
theorem payout_eq_equity {a : Account} (hp : a.pos = 0) (hn : 0 ≤ a.pnl) (o : Nat) :
    (payout a : Int) = equityAt o a := by
  simp [payout, equityAt, markPnl, hp]; omega

theorem sum_replicate (n s : Nat) : (List.replicate n s).sum = n * s := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem seasonReset_conserved {g g' : Game} (h : seasonReset g = some g') : Conserved g' := by
  unfold seasonReset at h; split at h
  · cases h; simp [Conserved, vaults]
  · cases h

end Soon.Game
