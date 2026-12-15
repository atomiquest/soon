import Soon.Engine

/-!
# S👀N lite: the rules of the play-money game

`docs/lite-v1.md` is the plan. This file is its rules as pure functions, with proofs:

- **Heat from counters.** A market keeps timestamped readings of one post's public counters (replies,
  reposts, quotes). `S` is the post's pace: how much they grew over the last hour, quotes counted three
  times, measured from the counters an hour ago as read off the line between the two readings around that
  moment. A post younger than an hour has everything it has scaled up to an hour. Heat is
  `100 × log2 (1 + S)`, rounded down to one decimal, never below 1.0, in the engine's 1e6 scale.
- **Market lifetime.** A market closes 12 hours after it opens. After that it takes no reading and no trade,
  its heat stays at the last heat, and positions are closed there.
- **House quote.** The LP's price is heat, moved by how one-sided the players are, plus or minus 0.5% of heat.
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

/-- Heat is a pace: engagement per hour. -/
def window : Nat := 3600

/-- A post younger than this is treated as this old when its pace is scaled up to an hour: ten minutes. It
keeps the first minutes of a post from being multiplied by hundreds. -/
def minAge : Nat := 600

/-- `3 × new quotes + new replies + new reposts` between two readings. A counter that went down counts as no
growth. -/
def grown (base latest : Counters) : Nat :=
  3 * (latest.quotes - base.quotes) + (latest.replies - base.replies) + (latest.reposts - base.reposts)

/-- Readings are kept newest first. The latest reading at `now` is the newest one not after `now`. -/
def latestAt (now : Nat) (l : List Snapshot) : Option Snapshot := l.find? (fun s => decide (s.time ≤ now))

/-- No engagement at all: what a post has when it is published. -/
def Counters.zero : Counters := ⟨0, 0, 0⟩

/-- A number that was `x0` at time `t0` and is `x1` at time `t1`, at a time `t` in between: on the straight
line, rounded down. -/
def lerpN (x0 x1 t0 t1 t : Nat) : Nat := x0 + (x1 - x0) * (t - t0) / (t1 - t0)

/-- The counters at time `t` between an older reading and a newer one: each counter on the straight line
between the two, rounded down. -/
def lerp (old new : Snapshot) (t : Nat) : Counters :=
  ⟨lerpN old.c.replies new.c.replies old.time new.time t,
   lerpN old.c.reposts new.c.reposts old.time new.time t,
   lerpN old.c.quotes new.c.quotes old.time new.time t⟩

/-- The counters at any time `t`, from the readings (newest first): at or after the newest reading, that
reading; between two readings, the straight line between them; before the oldest reading, which is the
moment the post was published, zero. -/
def interpAt (t : Nat) : List Snapshot → Counters
  | [] => Counters.zero
  | [s] => if s.time ≤ t then s.c else Counters.zero
  | s :: s' :: rest =>
    if s.time ≤ t then s.c
    else if s'.time ≤ t then lerp s' s t
    else interpAt t (s' :: rest)

/-- When the post was published: the time of the oldest reading. -/
def postTime : List Snapshot → Nat
  | [] => 0
  | [s] => s.time
  | _ :: s' :: rest => postTime (s' :: rest)

/-- `S` at time `now`: the post's pace, weighted engagement per hour.

Once the post is an hour old it is what the counters grew by over the last hour, measured from the counters
an hour ago (read off the line between the two readings around that moment). A younger post has no full hour
to look at, so everything it has is scaled up to an hour, with its age counted as at least ten minutes. -/
def scoreAt (now : Nat) (l : List Snapshot) : Nat :=
  match latestAt now l with
  | none => 0
  | some a =>
    if postTime l + window ≤ now then grown (interpAt (now - window) l) a.c
    else grown Counters.zero a.c * window / max minAge (now - postTime l)

/-- Readings in order: each one is no earlier than the ones before it, and no counter is lower. -/
def Ordered (l : List Snapshot) : Prop :=
  l.Pairwise (fun newer older => older.time ≤ newer.time ∧ older.c.le newer.c)

theorem grown_antitone {b b' a : Counters} (h : b.le b') : grown b' a ≤ grown b a := by
  obtain ⟨h1, h2, h3⟩ := h; unfold grown; omega

theorem Counters.le_refl (a : Counters) : a.le a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Counters.le_trans {a b c : Counters} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

theorem Counters.zero_le (a : Counters) : Counters.zero.le a := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem lerpN_ge (x0 x1 t0 t1 t : Nat) : x0 ≤ lerpN x0 x1 t0 t1 t := Nat.le_add_right _ _

/-- The line never passes the newer value. -/
theorem lerpN_le {x0 x1 t0 t1 t : Nat} (hx : x0 ≤ x1) (ht : t ≤ t1) : lerpN x0 x1 t0 t1 t ≤ x1 := by
  have h : (x1 - x0) * (t - t0) / (t1 - t0) ≤ x1 - x0 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold lerpN; omega

/-- The line only goes up with time. -/
theorem lerpN_mono (x0 x1 t0 t1 : Nat) {t t' : Nat} (h : t ≤ t') : lerpN x0 x1 t0 t1 t ≤ lerpN x0 x1 t0 t1 t' := by
  unfold lerpN
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) _

theorem lerp_ge (old new : Snapshot) (t : Nat) : old.c.le (lerp old new t) :=
  ⟨lerpN_ge _ _ _ _ _, lerpN_ge _ _ _ _ _, lerpN_ge _ _ _ _ _⟩

theorem lerp_le {old new : Snapshot} {t : Nat} (hc : old.c.le new.c) (ht : t ≤ new.time) :
    (lerp old new t).le new.c :=
  ⟨lerpN_le hc.1 ht, lerpN_le hc.2.1 ht, lerpN_le hc.2.2 ht⟩

theorem lerp_mono (old new : Snapshot) {t t' : Nat} (h : t ≤ t') : (lerp old new t).le (lerp old new t') :=
  ⟨lerpN_mono _ _ _ _ h, lerpN_mono _ _ _ _ h, lerpN_mono _ _ _ _ h⟩

/-- The counters at any time are at most the newest reading's. -/
theorem interpAt_le_head (t : Nat) : ∀ {s : Snapshot} {rest : List Snapshot},
    Ordered (s :: rest) → (interpAt t (s :: rest)).le s.c
  | s, [], _ => by
    unfold interpAt; split
    · exact Counters.le_refl _
    · exact Counters.zero_le _
  | s, s' :: rest, ho => by
    have ho' := List.pairwise_cons.mp ho
    have hs' := ho'.1 s' List.mem_cons_self
    unfold interpAt; split
    · exact Counters.le_refl _
    · rename_i h1
      split
      · exact lerp_le hs'.2 (by omega)
      · exact Counters.le_trans (interpAt_le_head t ho'.2) hs'.2

/-- **The counters read off the readings only go up with time.** -/
theorem interpAt_mono {t t' : Nat} (h : t ≤ t') : ∀ {l : List Snapshot},
    Ordered l → (interpAt t l).le (interpAt t' l)
  | [], _ => Counters.le_refl _
  | [s], _ => by
    unfold interpAt
    by_cases h1 : s.time ≤ t
    · have h2 : s.time ≤ t' := Nat.le_trans h1 h
      simp only [h1, h2, ↓reduceIte]; exact Counters.le_refl _
    · simp only [h1, ↓reduceIte]; exact Counters.zero_le _
  | s :: s' :: rest, ho => by
    have ho' := List.pairwise_cons.mp ho
    have hs' := ho'.1 s' List.mem_cons_self
    by_cases h1 : s.time ≤ t
    · have h2 : s.time ≤ t' := Nat.le_trans h1 h
      unfold interpAt
      simp only [h1, h2, ↓reduceIte]; exact Counters.le_refl _
    · by_cases h2 : s.time ≤ t'
      · have e : interpAt t' (s :: s' :: rest) = s.c := by unfold interpAt; simp only [h2, ↓reduceIte]
        rw [e]; exact interpAt_le_head t ho
      · by_cases h3 : s'.time ≤ t
        · have h4 : s'.time ≤ t' := Nat.le_trans h3 h
          unfold interpAt
          simp only [h1, h2, h3, h4, ↓reduceIte]; exact lerp_mono s' s h
        · by_cases h4 : s'.time ≤ t'
          · have e : interpAt t' (s :: s' :: rest) = lerp s' s t' := by
              unfold interpAt; simp only [h2, h4, ↓reduceIte]
            have e0 : interpAt t (s :: s' :: rest) = interpAt t (s' :: rest) := by
              rw [interpAt]; simp only [h1, h3, ↓reduceIte]
            rw [e, e0]
            exact Counters.le_trans (interpAt_le_head t ho'.2) (lerp_ge s' s t')
          · have e : interpAt t' (s :: s' :: rest) = interpAt t' (s' :: rest) := by
              rw [interpAt]; simp only [h2, h4, ↓reduceIte]
            have e0 : interpAt t (s :: s' :: rest) = interpAt t (s' :: rest) := by
              rw [interpAt]; simp only [h1, h3, ↓reduceIte]
            rw [e, e0]
            exact interpAt_mono h ho'.2

/-- The score of a post that is at least an hour old is at most everything it has. -/
theorem grown_le_zero (b a : Counters) : grown b a ≤ grown Counters.zero a :=
  grown_antitone (Counters.zero_le b)

/-- Scaling a young post's engagement up to an hour never makes it smaller. -/
theorem young_ge {g age : Nat} (h : age < window) : g ≤ g * window / max minAge age := by
  have hd : max minAge age ≤ window := by unfold minAge window at *; omega
  have hp : 0 < max minAge age := by unfold minAge; omega
  exact (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ hd)

/-- **Counters that stop growing give non-increasing heat.** If the latest reading at `now'` shows the same
counters as the latest reading at the earlier time `now`, the score at `now'` is no higher. For a post at
least an hour old the hour only moves forward, so it can only lose growth. For a younger post the same
engagement is spread over a longer age. And at the moment a post turns an hour old there is no jump up: see
`scoreAt_switch`. -/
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
      simp only [hc]
      by_cases h1 : postTime l + window ≤ now
      · have h2 : postTime l + window ≤ now' := Nat.le_trans h1 hn
        simp only [h1, h2, ↓reduceIte]
        exact grown_antitone (interpAt_mono (by omega) ho)
      · by_cases h2 : postTime l + window ≤ now'
        · simp only [h1, h2, ↓reduceIte]
          exact Nat.le_trans (grown_le_zero _ _) (young_ge (by unfold window at *; omega))
        · simp only [h1, h2, ↓reduceIte]
          exact Nat.div_le_div_left
            (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (Nat.sub_le_sub_right hn _) (Nat.le_max_right _ _)⟩)
            (Nat.lt_of_lt_of_le (by decide : 0 < minAge) (Nat.le_max_left _ _))

/-- **No jump when a post turns an hour old.** Take a time `now` at which the post is younger than an hour
and a later time `now'` at which it is an hour old or more. If no engagement came in between (the latest
readings show the same counters), the score after the switch is at most the score before it. -/
theorem scoreAt_switch {now now' : Nat} {l : List Snapshot} (ho : Ordered l)
    (hyoung : now < postTime l + window) (hold : postTime l + window ≤ now')
    (hsame : (latestAt now' l).map (·.c) = (latestAt now l).map (·.c)) :
    scoreAt now' l ≤ scoreAt now l :=
  scoreAt_nonincreasing ho (by omega) hsame

/-- At the switch itself, the hour-old score is what the young formula tends to: everything the post has
gained since it was published. -/
theorem scoreAt_old_le_total {now : Nat} {l : List Snapshot} {a : Snapshot} (ha : latestAt now l = some a)
    (hold : postTime l + window ≤ now) : scoreAt now l ≤ grown Counters.zero a.c := by
  unfold scoreAt; rw [ha]; simp only [hold, ↓reduceIte]; exact grown_le_zero _ _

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

/-- A market opens on submission. `c` is the post's counters at that moment and `age` is how long ago it was
published. A post starts at zero, so the market begins with two readings: zero at the time of the post, and
`c` now. Its first heat is then the buzz the post already has, not the 1.0 floor: a market that opened at the
floor and jumped at its first reading would hand the first trader the whole jump. -/
def openMarket (now age : Nat) (c : Counters) : Market := ⟨now, [⟨now, c⟩, ⟨now - age, ⟨0, 0, 0⟩⟩]⟩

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

theorem openMarket_ordered (now age : Nat) (c : Counters) : Ordered (openMarket now age c).snaps := by
  simp [Ordered, openMarket, Counters.le]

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

/-- How deep the house's book is: players being net long (or short) this much, in play USDC of notional,
moves the price by 100%. -/
def depth : Nat := 50000 * 1000000

/-- The house's price before the spread, for a trade of `size` when players are already net `net` units long
(negative: net short). It is heat, moved by how one-sided the players are: each unit costs
`heat × (1 + notional the players hold / depth)`, and a trade pays the average over the units it moves, which
is the price at `net + size / 2`. Never below a tenth of heat.

Why: when this was added heat measured growth over 6 hours and climbed for hours as that window filled, so at
a price that ignored demand "buy early" was free money from the house. Heat is a pace now (`scoreAt`), but
whatever in it can still be foreseen is priced the same way. With this, the players who agree push the price to where
the edge is gone, and the first of them gets a better price than the last. -/
def mid (h : Nat) (net size : Int) : Nat :=
  max (h / 10) (((h : Int) + (((h : Int) * h * (2 * net + size)).tdiv (2 * scale * depth))).toNat)

/-- The LP's price for a trade of `size`: a buyer (`0 ≤ size`) pays mid + 0.5% of heat, a seller gets
mid − 0.5% of heat. -/
def quote (h : Nat) (net size : Int) : Nat :=
  if 0 ≤ size then mid h net size + halfSpread h else mid h net size - halfSpread h

/-- Heat has one decimal in a 1e6 scale, so 0.5% of it is a whole number. -/
theorem halfSpread_exact (S : Nat) : 200 * halfSpread (heatOf S) = heatOf S := by
  unfold halfSpread heatOf spreadBps; omega

/-- With the players flat on average over the trade, the price is heat. -/
theorem mid_flat (h : Nat) (net size : Int) (hz : 2 * net + size = 0) : mid h net size = h := by
  unfold mid; rw [hz]; simp; omega

/-- The price never falls below a tenth of heat, however short the players are. -/
theorem mid_ge (h : Nat) (net size : Int) : h / 10 ≤ mid h net size := Nat.le_max_left _ _

/-- The more the players already hold, the more the next unit costs. -/
theorem mid_mono (h : Nat) {net net' : Int} (size : Int) (hn : net ≤ net') : mid h net size ≤ mid h net' size := by
  unfold mid
  have hh : (0 : Int) ≤ (h : Int) * h := Int.mul_nonneg (Int.natCast_nonneg h) (Int.natCast_nonneg h)
  have key : (h : Int) * h * (2 * net + size) ≤ (h : Int) * h * (2 * net' + size) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hh
  have := Int.tdiv_le_tdiv (c := 2 * scale * depth) (by decide) key
  omega

/-- Buying and selling back the same size at the same heat happens at the same mid, so nothing is gained by
the round trip and the two spreads are lost: the price cannot be gamed by trading back and forth. -/
theorem mid_round_trip (h : Nat) (net size : Int) : mid h (net + size) (-size) = mid h net size := by
  have e : 2 * (net + size) + -size = 2 * net + size := by omega
  unfold mid; rw [e]

theorem quote_round_trip (h : Nat) (net size : Int) (hs : 0 < size) :
    quote h (net + size) (-size) + 2 * halfSpread h = quote h net size := by
  have hl : halfSpread h ≤ mid h net size := by
    have := mid_ge h net size; unfold halfSpread spreadBps; omega
  unfold quote; rw [mid_round_trip]
  have h1 : (0 : Int) ≤ size := by omega
  have h2 : ¬ ((0 : Int) ≤ -size) := by omega
  simp only [h1, h2, ↓reduceIte]; omega

/-- A trade against the house. It is the engine's `trade`, except that only the player's margin is checked:
the house LP is the mint (see `Soon/Game.lean`), so it has no margin to keep, and a house that is behind must
still let players close. Not from Percolator. -/
def tradeHouse (e : Engine) (u lp : Nat) (size : Int) (exec o bps : Nat) : Option Engine :=
  match e.accounts[u]?, e.accounts[lp]? with
  | some au, some al =>
    let tp := (((o : Int) - (exec : Int)) * size).tdiv scale
    let au' := { settle o au with pos := au.pos + size, pnl := (settle o au).pnl + tp }
    let al' := { settle o al with pos := al.pos - size, pnl := (settle o al).pnl - tp }
    if u ≠ lp ∧ marginOk o bps au' = true then
      some { e with accounts := (e.accounts.set u au').set lp al' }
    else none
  | _, _ => none

/-- A trade against the house keeps the balance sheet exact: what the player makes on execution, the house
loses. -/
theorem tradeHouse_inv {e e' : Engine} {u lp : Nat} {size : Int} {exec o bps : Nat}
    (h : tradeHouse e u lp size exec o bps = some e') (hi : Inv o e) : Inv o e' := by
  unfold tradeHouse at h; split at h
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

theorem tradeHouse_vault {e e' : Engine} {u lp : Nat} {size : Int} {exec o bps : Nat}
    (h : tradeHouse e u lp size exec o bps = some e') : e'.vault = e.vault := by
  unfold tradeHouse at h; split at h
  · simp only at h; split at h <;> cases h; rfl
  · cases h

/-- What the players hold in total at a table whose house LP is account `lp`: the opposite of the house. -/
def playersNet (e : Engine) (lp : Nat) : Int := -((e.accounts[lp]?.map (·.pos)).getD 0)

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
    tradeHouse e u lp size (quote (heatAt m now) (playersNet e lp) size) (heatAt m now) (marginBps m now)
  else none

/-- A trade in the game keeps the balance sheet exact. -/
theorem tradeAt_inv {e e' : Engine} {m : Market} {now u lp : Nat} {size : Int}
    (h : tradeAt e m now u lp size = some e') (hi : Inv (heatAt m now) e) : Inv (heatAt m now) e' := by
  unfold tradeAt at h; split at h
  · exact tradeHouse_inv h hi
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
