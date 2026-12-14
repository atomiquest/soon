import Soon.Engine

/-!
# S👀N lite: the rules of the play-money game

`docs/lite-v1.md` is the plan. This file is its rules as pure functions, with proofs:

- **Heat from counters.** A market keeps timestamped readings of one post's public counters (replies,
  reposts, quotes). `S` is how much they grew over the last 6 hours (since the market opened, if it is
  younger), quotes counted three times. Heat is `100 × log2 (1 + S)`, rounded down to one decimal, never
  below 1.0, in the engine's 1e6 scale.
- **Market lifetime.** A market closes 12 hours after it opens. After that it takes no reading and no trade,
  its heat stays at the last heat, and positions are closed there.
- **House quote.** The LP sells at heat + 0.5% and buys at heat − 0.5%.
- **Spotter bonus and season reset.** Play money enters the vault and the account together, so the engine's
  balance sheet (`Inv`) still holds.

Times are in seconds. Money is play USDC with 6 decimals, like the engine's prices.

Not from Percolator: these are the game's own rules. They call the engine (`trade`, `deposit`) and add one
operation of their own, `closeAt`, described where it is defined.
-/

namespace Soon.Lite

/-! ## Heat from a score

There are no real numbers here, so `log2` is computed exactly on integers: `⌊1000 × log2 n⌋` is the number of
times 2 divides into `n ^ 1000`, which is `Nat.log2 (n ^ 1000)`. That is `100 × log2 n` in tenths, rounded
down, with no approximation step in between. -/

/-- Heat has one decimal and is 100 × the logarithm, so the logarithm is taken to a thousandth. -/
def prec : Nat := 1000

/-- `⌊1000 × log2 n⌋`: a tenth of a heat point per unit. -/
def log2x1000 (n : Nat) : Nat := Nat.log2 (n ^ prec)

/-- Heat in tenths of a point: `100 × log2 (1 + S)` rounded down to one decimal, and never below 1.0. -/
def heatTenths (S : Nat) : Nat := max 10 (log2x1000 (1 + S))

/-- Heat in the engine's 1e6 scale. Always a multiple of 100,000 (one decimal). -/
def heatOf (S : Nat) : Nat := heatTenths S * 100000

/-- **The error bound of the logarithm.** With `t = log2x1000 n`: `2 ^ t ≤ n ^ 1000 < 2 ^ (t + 1)`, which
says `t ≤ 1000 × log2 n < t + 1`. So `t / 10` is below the true `100 × log2 n` by less than 0.1 heat points
and is never above it: it is the true value rounded down to one decimal. -/
theorem log2x1000_bound {n : Nat} (hn : 0 < n) :
    2 ^ log2x1000 n ≤ n ^ prec ∧ n ^ prec < 2 ^ (log2x1000 n + 1) := by
  have h : n ^ prec ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn)
  exact ⟨Nat.log2_self_le h, Nat.lt_log2_self⟩

/-- The bound pins the value down: no other integer satisfies it. -/
theorem log2x1000_unique {n t : Nat} (hn : 0 < n) (h1 : 2 ^ t ≤ n ^ prec) (h2 : n ^ prec < 2 ^ (t + 1)) :
    t = log2x1000 n := by
  have h : n ^ prec ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn)
  have a : t ≤ log2x1000 n := (Nat.le_log2 h).mpr h1
  have b : log2x1000 n < t + 1 := (Nat.log2_lt h).mpr h2
  omega

theorem log2x1000_mono {n m : Nat} (hn : 0 < n) (h : n ≤ m) : log2x1000 n ≤ log2x1000 m := by
  have hm : m ^ prec ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (Nat.lt_of_lt_of_le hn h))
  exact (Nat.le_log2 hm).mpr (Nat.le_trans (log2x1000_bound hn).1 (Nat.pow_le_pow_left h prec))

/-- Heat is at least 1.0. -/
theorem heatOf_ge_one (S : Nat) : 1000000 ≤ heatOf S := by
  have : 10 ≤ heatTenths S := Nat.le_max_left _ _
  unfold heatOf; omega

/-- More engagement never means less heat. -/
theorem heatOf_mono {S S' : Nat} (h : S ≤ S') : heatOf S ≤ heatOf S' := by
  have m : log2x1000 (1 + S) ≤ log2x1000 (1 + S') := log2x1000_mono (by omega) (by omega)
  have : heatTenths S ≤ heatTenths S' := by unfold heatTenths; omega
  unfold heatOf; omega

/-- A post nobody engaged with sits at the floor, 1.0. -/
theorem heatOf_zero : heatOf 0 = 1000000 := by decide +kernel

/-- One new reply is `100 × log2 2 = 100.0`; 1023 points of engagement are `100 × log2 1024 = 1000.0`. -/
theorem heatOf_one : heatOf 1 = 100000000 := by decide +kernel
theorem heatOf_1023 : heatOf 1023 = 1000000000 := by decide +kernel

/-! ## The score from counter readings -/

/-- A post's public counters, as X reports them. -/
structure Counters where
  replies : Nat
  reposts : Nat
  quotes : Nat
deriving Repr, DecidableEq

/-- Every counter of `a` is at most that of `b`. -/
def Counters.le (a b : Counters) : Prop :=
  a.replies ≤ b.replies ∧ a.reposts ≤ b.reposts ∧ a.quotes ≤ b.quotes

/-- The larger of each counter. -/
def Counters.max (a b : Counters) : Counters :=
  ⟨Nat.max a.replies b.replies, Nat.max a.reposts b.reposts, Nat.max a.quotes b.quotes⟩

/-- One reading of the counters, at a time in seconds. -/
structure Snapshot where
  time : Nat
  c : Counters
deriving Repr, DecidableEq

/-- Heat looks at the last 6 hours. -/
def window : Nat := 6 * 3600

/-- `3 × new quotes + new replies + new reposts` between two readings. A counter that went down counts as no
growth. -/
def grown (base latest : Counters) : Nat :=
  3 * (latest.quotes - base.quotes) + (latest.replies - base.replies) + (latest.reposts - base.reposts)

/-- Readings are kept newest first. The latest reading at `now` is the newest one not after `now`. -/
def latestAt (now : Nat) (l : List Snapshot) : Option Snapshot := l.find? (fun s => decide (s.time ≤ now))

/-- The reading growth is measured from: the newest one that is at least 6 hours old or, when the market is
younger than that, the oldest one, which is the reading taken when the market opened. -/
def baseAt (now : Nat) : List Snapshot → Option Snapshot
  | [] => none
  | s :: t => if t.isEmpty || decide (s.time + window ≤ now) then some s else baseAt now t

/-- `S` at time `now`: what the counters grew by over the last 6 hours, or since the market opened. -/
def scoreAt (now : Nat) (l : List Snapshot) : Nat :=
  match latestAt now l with
  | none => 0
  | some a =>
    match baseAt now l with
    | none => 0
    | some b => grown b.c a.c

/-- Readings in order: each one is no earlier than the ones before it, and no counter is lower. -/
def Ordered (l : List Snapshot) : Prop :=
  l.Pairwise (fun newer older => older.time ≤ newer.time ∧ older.c.le newer.c)

theorem grown_antitone {b b' a : Counters} (h : b.le b') : grown b' a ≤ grown b a := by
  obtain ⟨h1, h2, h3⟩ := h; unfold grown; omega

theorem baseAt_mem {now : Nat} : ∀ {l : List Snapshot} {b : Snapshot}, baseAt now l = some b → b ∈ l
  | [], b, h => by simp [baseAt] at h
  | s :: t, b, h => by
    unfold baseAt at h; split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (baseAt_mem h)

theorem baseAt_eq_none {now : Nat} : ∀ {l : List Snapshot}, baseAt now l = none → l = []
  | [], _ => rfl
  | s :: t, h => by
    unfold baseAt at h; split at h
    · cases h
    · rename_i hc
      have := baseAt_eq_none h
      simp [this] at hc

/-- As time passes, the reading growth is measured from only moves forward. -/
theorem baseAt_later {now now' : Nat} (hn : now ≤ now') : ∀ {l : List Snapshot} {b b' : Snapshot},
    Ordered l → baseAt now l = some b → baseAt now' l = some b' → b.c.le b'.c
  | [], b, b', _, h, _ => by simp [baseAt] at h
  | s :: t, b, b', ho, h, h' => by
    have ho' := List.pairwise_cons.mp ho
    unfold baseAt at h h'
    split at h
    · rename_i hc
      have hc' : (t.isEmpty || decide (s.time + window ≤ now')) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
        rcases hc with hc | hc
        · exact Or.inl hc
        · exact Or.inr (Nat.le_trans hc hn)
      simp only [hc', ↓reduceIte] at h'
      cases h; cases h'
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · split at h'
      · cases h'
        exact (ho'.1 b (baseAt_mem h)).2
      · exact baseAt_later hn ho'.2 h h'

/-- **Counters that stop growing give non-increasing heat.** If the latest reading at `now'` shows the same
counters as the latest reading at the earlier time `now`, the score at `now'` is no higher: the window only
moves forward, so it can only lose growth. -/
theorem scoreAt_nonincreasing {now now' : Nat} {l : List Snapshot} (ho : Ordered l) (hn : now ≤ now')
    (hsame : (latestAt now' l).map (·.c) = (latestAt now l).map (·.c)) :
    scoreAt now' l ≤ scoreAt now l := by
  unfold scoreAt
  cases ha : latestAt now l with
  | none =>
    rw [ha] at hsame
    cases ha' : latestAt now' l with
    | none => simp
    | some a' => rw [ha'] at hsame; simp at hsame
  | some a =>
    rw [ha] at hsame
    cases ha' : latestAt now' l with
    | none => simp
    | some a' =>
      rw [ha'] at hsame
      have hc : a'.c = a.c := by simpa using hsame
      cases hb' : baseAt now' l with
      | none => simp
      | some b' =>
        cases hb : baseAt now l with
        | none => rw [baseAt_eq_none hb] at hb'; simp [baseAt] at hb'
        | some b =>
          simp only [hc]
          exact grown_antitone (baseAt_later hn ho hb hb')

/-- The same, for heat. -/
theorem heat_nonincreasing {now now' : Nat} {l : List Snapshot} (ho : Ordered l) (hn : now ≤ now')
    (hsame : (latestAt now' l).map (·.c) = (latestAt now l).map (·.c)) :
    heatOf (scoreAt now' l) ≤ heatOf (scoreAt now l) :=
  heatOf_mono (scoreAt_nonincreasing ho hn hsame)

/-! ## A market's lifetime -/

/-- A market closes 12 hours after it opens. By 48 hours, the first plan, nearly every post has gone quiet and
every market ended at the floor; at 12 hours a post is still being talked about. -/
def lifetime : Nat := 12 * 3600

/-- One market per post: when it opened, and the readings of the post's counters, newest first. -/
structure Market where
  openedAt : Nat
  snaps : List Snapshot
deriving Repr

/-- A market opens on submission, with the counters read at that moment. -/
def openMarket (now : Nat) (c : Counters) : Market := ⟨now, [⟨now, c⟩]⟩

def closesAt (m : Market) : Nat := m.openedAt + lifetime

def isOpen (m : Market) (now : Nat) : Bool := decide (now < closesAt m)

/-- Store a new reading. Refused once the market is closed, or if the reading is older than the last one.
X's counters can drop (a deleted reply); a reading is stored as at least the last one, so stored counters
only ever go up. -/
def record (m : Market) (now : Nat) (c : Counters) : Option Market :=
  match m.snaps with
  | [] => none
  | h :: t =>
    if isOpen m now = true ∧ h.time ≤ now then some { m with snaps := ⟨now, c.max h.c⟩ :: h :: t } else none

/-- The market's heat at `now`. After the close it is the heat at the close: the last heat. -/
def heatAt (m : Market) (now : Nat) : Nat := heatOf (scoreAt (min now (closesAt m)) m.snaps)

/-- The last heat: what positions are closed at. -/
def finalHeat (m : Market) : Nat := heatAt m (closesAt m)

theorem openMarket_ordered (now : Nat) (c : Counters) : Ordered (openMarket now c).snaps := by
  simp [Ordered, openMarket]

/-- Every market built by `openMarket` and `record` has its readings in order, so `heat_nonincreasing`
applies to it. -/
theorem record_ordered {m m' : Market} {now : Nat} {c : Counters} (h : record m now c = some m')
    (ho : Ordered m.snaps) : Ordered m'.snaps := by
  unfold record at h; split at h
  · cases h
  · rename_i x t heq
    split at h
    · rename_i hc; cases h
      rw [heq] at ho
      have ho' := List.pairwise_cons.mp ho
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ho⟩
      have hx : x.c.le (c.max x.c) := ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hc.2, hx⟩
      · obtain ⟨t1, t2, t3, t4⟩ := ho'.1 b hb
        obtain ⟨x1, x2, x3⟩ := hx
        exact ⟨Nat.le_trans t1 hc.2, Nat.le_trans t2 x1, Nat.le_trans t3 x2, Nat.le_trans t4 x3⟩
    · cases h

/-- A reading changes neither when the market opened nor when it closes. -/
theorem record_closesAt {m m' : Market} {now : Nat} {c : Counters} (h : record m now c = some m') :
    m'.openedAt = m.openedAt ∧ closesAt m' = closesAt m := by
  unfold record at h; split at h
  · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl⟩

theorem heatAt_ge_one (m : Market) (now : Nat) : 1000000 ≤ heatAt m now := heatOf_ge_one _

/-- While a market is open, counters that stop growing give non-increasing heat. -/
theorem heatAt_nonincreasing {m : Market} {now now' : Nat} (ho : Ordered m.snaps) (hn : now ≤ now')
    (hc : now' ≤ closesAt m) (hsame : (latestAt now' m.snaps).map (·.c) = (latestAt now m.snaps).map (·.c)) :
    heatAt m now' ≤ heatAt m now := by
  unfold heatAt
  rw [Nat.min_eq_left hc, Nat.min_eq_left (Nat.le_trans hn hc)]
  exact heat_nonincreasing ho hn hsame

/-! ## The house quote and trading -/

/-- The house quotes heat ± 0.5%. -/
def spreadBps : Nat := 50

def halfSpread (h : Nat) : Nat := h * spreadBps / 10000

/-- The LP's price for a trade of `size`: a buyer (`0 ≤ size`) pays heat + 0.5%, a seller gets heat − 0.5%. -/
def quote (h : Nat) (size : Int) : Nat := if 0 ≤ size then h + halfSpread h else h - halfSpread h

/-- Heat has one decimal in a 1e6 scale, so 0.5% of it is a whole number: the quote involves no rounding. -/
theorem halfSpread_exact (S : Nat) : 200 * halfSpread (heatOf S) = heatOf S := by
  unfold halfSpread heatOf spreadBps; omega

theorem quote_bounds (h : Nat) (size : Int) :
    (0 ≤ size → quote h size = h + halfSpread h) ∧ (size < 0 → quote h size + halfSpread h = h) := by
  unfold quote halfSpread spreadBps
  constructor
  · intro hs; simp only [hs, ↓reduceIte]
  · intro hs
    have hn : ¬ (0 ≤ size) := by omega
    simp only [hn, ↓reduceIte]; omega

/-- The spread is always against the taker: the PnL a trade books at execution (`trade`'s
`(oracle − exec) × size / 1e6`) is never positive for the player, so never negative for the house. -/
theorem quote_house_edge (h : Nat) (size : Int) :
    ((((h : Nat) : Int) - ((quote h size : Nat) : Int)) * size).tdiv scale ≤ 0 := by
  have key : (((h : Nat) : Int) - ((quote h size : Nat) : Int)) * size ≤ 0 := by
    unfold quote; split
    · rename_i hs
      exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hs
    · rename_i hs
      have : halfSpread h ≤ h := by unfold halfSpread spreadBps; omega
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have := Int.tdiv_le_tdiv (c := scale) (by decide) key
  simpa using this

/-- A market is young for its first hour. -/
def youngFor : Nat := 3600

/-- Initial margin: 5x at most, and 2x in a market's first hour (the same caps as `Soon/Heat.lean`). -/
def marginBps (m : Market) (now : Nat) : Nat := if now < m.openedAt + youngFor then 5000 else 2000

theorem marginBps_floor (m : Market) (now : Nat) :
    2000 ≤ marginBps m now ∧ (now < m.openedAt + youngFor → marginBps m now = 5000) := by
  unfold marginBps; split <;> simp_all

/-- A player's trade against the house LP: only while the market is open, at the house quote, marked at the
market's heat, within the leverage cap. It is the engine's `trade` with those four things filled in. -/
def tradeAt (e : Engine) (m : Market) (now u lp : Nat) (size : Int) : Option Engine :=
  if isOpen m now = true then
    trade e u lp size (quote (heatAt m now) size) (heatAt m now) (marginBps m now)
  else none

/-- A trade in the game keeps the balance sheet exact. -/
theorem tradeAt_inv {e e' : Engine} {m : Market} {now u lp : Nat} {size : Int}
    (h : tradeAt e m now u lp size = some e') (hi : Inv (heatAt m now) e) : Inv (heatAt m now) e' := by
  unfold tradeAt at h; split at h
  · exact trade_inv h hi
  · cases h

/-- **Nothing changes a closed market.** Once a market is closed it takes no reading and no trade, and its
heat is the last heat, whatever the time. -/
theorem closed_is_final {m : Market} {now : Nat} (hc : isOpen m now = false) (c : Counters) (e : Engine)
    (u lp : Nat) (size : Int) :
    record m now c = none ∧ tradeAt e m now u lp size = none ∧ heatAt m now = finalHeat m := by
  refine ⟨?_, ?_, ?_⟩
  · unfold record; split
    · rfl
    · simp [hc]
  · simp [tradeAt, hc]
  · have : closesAt m ≤ now := by simpa [isOpen] using hc
    unfold finalHeat heatAt
    rw [Nat.min_eq_right this, Nat.min_self]

/-! ## Closing positions at the last heat -/

/-- Close an account's position at heat `o`: realize the mark, drop the position, pay a loss from capital
and write off what capital cannot cover.

Not from Percolator. It is the close-out the engine's `liquidate` does, without the test that the account is
under maintenance margin: when a market has ended every position is closed, healthy or not. Like `liquidate`
it needs no counterparty; the LP's own position is closed the same way, at the same heat. -/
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

/-- After closing, the account holds no position and owes nothing, so its value no longer depends on heat. -/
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

/-- Positions close at the last heat, and only once the market is closed. -/
def closePosition (e : Engine) (m : Market) (now i : Nat) : Option Engine :=
  if isOpen m now = true then none else closeAt e i (finalHeat m)

theorem closePosition_inv {e e' : Engine} {m : Market} {now i : Nat} (h : closePosition e m now i = some e')
    (hi : Inv (finalHeat m) e) : Inv (finalHeat m) e' := by
  unfold closePosition at h; split at h
  · cases h
  · exact closeAt_inv h hi

/-! ## Play money: the spotter bonus and the season reset -/

/-- One play USDC, with 6 decimals. -/
def usdc : Nat := 1000000

/-- The first player to submit a post gets 250. -/
def spotterBonus : Nat := 250 * usdc

/-- Every player starts a season with 10,000. -/
def seasonStart : Nat := 10000 * usdc

/-- Pay the spotter bonus: a deposit, so the play money enters the vault and the account together. -/
def paySpotter (e : Engine) (i : Nat) : Option Engine := deposit e i spotterBonus

theorem paySpotter_inv {e e' : Engine} {i o : Nat} (h : paySpotter e i = some e') (hi : Inv o e) : Inv o e' :=
  deposit_inv h hi

/-- The bonus is exactly 250, to that account's capital and to the vault. -/
theorem paySpotter_adds {e e' : Engine} {i : Nat} (h : paySpotter e i = some e') :
    ∃ a, e.accounts[i]? = some a ∧ e'.vault = e.vault + spotterBonus ∧
      e'.accounts = e.accounts.set i { a with capital := a.capital + spotterBonus } := by
  unfold paySpotter deposit at h; split at h
  · cases h
  · rename_i a ha; cases h; exact ⟨a, ha, rfl, rfl⟩

/-- An account at the start of a season: its balance, nothing else. -/
def fresh (amt : Nat) : Account := { capital := amt, pnl := 0, pos := 0, entry := 0 }

/-- What each account starts a season with: 10,000 for a player, `lpStart` for the house LP. -/
def startingBalances (n lp lpStart : Nat) : List Nat :=
  (List.range n).map (fun i => if i = lp then lpStart else seasonStart)

/-- Start a new season: every player has exactly 10,000 and the house LP `lpStart`, and the vault holds
exactly those balances (plus insurance). Balances and vault are set together, as a deposit of each starting
balance into an empty engine would. Refused while any account still holds a position: close the markets
first. -/
def seasonReset (e : Engine) (lp lpStart : Nat) : Option Engine :=
  if e.accounts.all (fun a => a.pos == 0) = true then
    let b := startingBalances e.accounts.length lp lpStart
    some { vault := b.sum + e.insurance, insurance := e.insurance, lossAccum := 0, accounts := b.map fresh }
  else none

theorem sumOf_fresh (o : Nat) : ∀ b : List Nat, sumOf (equityAt o) (b.map fresh) = ((b.sum : Nat) : Int)
  | [] => by simp [sumOf]
  | x :: b => by
    have ih := sumOf_fresh o b
    simp [sumOf, equityAt, fresh, markPnl] at ih ⊢; omega

/-- After a reset the balance sheet is exact at every heat, whatever state the last season ended in. -/
theorem seasonReset_inv {e e' : Engine} {lp lpStart : Nat} (h : seasonReset e lp lpStart = some e') (o : Nat) :
    Inv o e' := by
  unfold seasonReset at h; split at h
  · cases h
    simp only [Inv, sumOf_fresh]; omega
  · cases h

/-- After a reset there are as many accounts as before; each player has exactly 10,000 and the LP `lpStart`,
with no PnL and no position. -/
theorem seasonReset_balances {e e' : Engine} {lp lpStart : Nat} (h : seasonReset e lp lpStart = some e') :
    e'.accounts.length = e.accounts.length ∧
    ∀ i a, e'.accounts[i]? = some a → a = fresh (if i = lp then lpStart else seasonStart) := by
  unfold seasonReset at h; split at h
  · cases h
    refine ⟨by simp [startingBalances], fun i a ha => ?_⟩
    simp only [startingBalances, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [List.getElem_range] at hj
    subst hj; rfl
  · cases h

/-- A reset never erases an open position. -/
theorem seasonReset_needs_flat {e e' : Engine} {lp lpStart : Nat} (h : seasonReset e lp lpStart = some e') :
    ∀ a ∈ e.accounts, a.pos = 0 := by
  unfold seasonReset at h; split at h
  · rename_i hall
    intro a ha
    simpa using List.all_eq_true.mp hall a ha
  · cases h

end Soon.Lite
