import Soon.Rumor

/-!
# The SOON index: proofs

Theorems about the definitions in `Soon/Rumor.lean` (`docs/soon-perp.md` is the design). That file is not
changed here: where a statement asked for turned out false for the definitions as written, this file says so
next to it, with an example that evaluates.

## Part 1: the bleed

The bleed is the fraction of the line that is left: it starts at one, halves every half-life, and never goes
up.
-/

namespace Soon.Rumor

/-- What the bleed is at the start of the half-life that `t` falls in: one, halved once per half-life gone. -/
def bleedBase (half t : Nat) : Nat := unit / 2 ^ (t / half)

theorem bleed_eq (half t : Nat) :
    bleed half t = bleedBase half t - bleedBase half t * (t % half) / (2 * half) := rfl

/-- The bleed never exceeds its value at the start of the current half-life. -/
theorem bleed_le_base (half t : Nat) : bleed half t ≤ bleedBase half t := by
  rw [bleed_eq]; exact Nat.sub_le _ _

theorem bleedBase_le_unit (half t : Nat) : bleedBase half t ≤ unit := Nat.div_le_self _ _

/-- The bleed is at most one. -/
theorem bleed_le_unit (half t : Nat) : bleed half t ≤ unit :=
  Nat.le_trans (bleed_le_base half t) (bleedBase_le_unit half t)

/-- Nothing has bled away when the market opens. -/
theorem bleed_zero (half : Nat) : bleed half 0 = unit := by
  simp [bleed_eq, bleedBase]

/-- After `n` whole half-lives the bleed is one over `2^n` (rounded down to a millionth). -/
theorem bleed_at_halvings (half n : Nat) (h : 0 < half) : bleed half (n * half) = unit / 2 ^ n := by
  rw [bleed_eq]
  simp [bleedBase, Nat.mul_div_cancel _ h]

/-- Within a half-life the bleed loses at most half of what it started the half-life with. -/
theorem half_base_le_bleed {half : Nat} (h : 0 < half) (t : Nat) : bleedBase half t / 2 ≤ bleed half t := by
  rw [bleed_eq]
  have hr : t % half < half := Nat.mod_lt _ h
  have hle : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t / 2 := by
    have h1 : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t * half / (2 * half) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt hr))
    have h2 : bleedBase half t * half / (2 * half) = bleedBase half t / 2 :=
      Nat.mul_div_mul_right _ _ h
    omega
  omega

/-- A later half-life starts from at most half of where the one before it started. -/
theorem bleedBase_halves {half t t' : Nat} (hq : t / half < t' / half) :
    bleedBase half t' ≤ bleedBase half t / 2 := by
  unfold bleedBase
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hq) (Nat.pow_pos (by decide))

/-- **The bleed never goes up.** -/
theorem bleed_antitone {half t t' : Nat} (h : 0 < half) (ht : t ≤ t') : bleed half t' ≤ bleed half t := by
  have hq : t / half ≤ t' / half := Nat.div_le_div_right ht
  rcases Nat.lt_or_ge (t / half) (t' / half) with hlt | hge
  · -- a later half-life: it starts at or below half of this one's start, which this one never goes under
    exact Nat.le_trans (bleed_le_base half t')
      (Nat.le_trans (bleedBase_halves hlt) (half_base_le_bleed h t))
  · -- the same half-life: the same start, and more of it gone
    have he : t / half = t' / half := Nat.le_antisymm hq hge
    have hb : bleedBase half t' = bleedBase half t := by unfold bleedBase; rw [he]
    have hm : t % half ≤ t' % half := by
      have e1 := Nat.div_add_mod t half
      have e2 := Nat.div_add_mod t' half
      rw [he] at e1
      omega
    rw [bleed_eq, bleed_eq, hb]
    have : bleedBase half t * (t % half) / (2 * half) ≤ bleedBase half t * (t' % half) / (2 * half) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)
    omega

/-! ## Part 2: the line, the price, the cost of one trade -/

/-! ### Rounding up -/

/-- What a cost is divided by: twice a million cubed. -/
theorem costDen_eq : ((2 * unit * unit * unit : Nat) : Int) = 2000000000000000000 := by decide

/-- Rounding up never gives less than the exact value. -/
theorem le_cdiv_mul (x : Int) : x ≤ 2000000000000000000 * cdiv x (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

/-- Rounding the parts up and adding gives at least the whole rounded up. -/
theorem cdiv_add_le (x y : Int) :
    cdiv (x + y) (2 * unit * unit * unit) ≤ cdiv x (2 * unit * unit * unit) + cdiv y (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

theorem cdiv_nonneg {x : Int} (h : 0 ≤ x) : 0 ≤ cdiv x (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

theorem cdiv_mono {x y : Int} (h : x ≤ y) : cdiv x (2 * unit * unit * unit) ≤ cdiv y (2 * unit * unit * unit) := by
  unfold cdiv; rw [costDen_eq]; omega

/-! ### The area under the line -/

/-- The area in terms of the level where the trade starts: `(2 × level + slope × size) × size`. -/
theorem area2_eq_level (c : Curve) (n s : Int) :
    area2 c n s = (2 * levelE c n + (c.slope : Int) * s) * s := by
  unfold area2 levelE
  congr 1
  rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (c.slope : Int) 2 n]
  omega

/-- **The area adds up**: going from `n` to `n + a` and then on to `n + a + b` is going from `n` to
`n + a + b`. So before rounding, the cost of a trade does not depend on how it is split. -/
theorem area2_add (c : Curve) (n a b : Int) : area2 c n a + area2 c (n + a) b = area2 c n (a + b) := by
  unfold area2
  generalize 2 * (c.opening : Int) * (unit : Int) = k
  generalize (c.slope : Int) = sl
  rw [Int.two_mul n, Int.two_mul (n + a)]
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

theorem area2_zero (c : Curve) (n : Int) : area2 c n 0 = 0 := by simp [area2]

/-- Selling back what was just bought covers exactly the same area. -/
theorem area2_back (c : Curve) (n s : Int) : area2 c (n + s) (-s) = -area2 c n s := by
  have h := area2_add c n s (-s)
  rw [Int.add_right_neg, area2_zero] at h
  omega

/-- Buying, from a position where the level is not negative, covers a non-negative area. -/
theorem area2_nonneg {c : Curve} {n s : Int} (hn : 0 ≤ levelE c n) (hs : 0 ≤ s) : 0 ≤ area2 c n s := by
  rw [area2_eq_level]
  exact Int.mul_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg _) hs)) hs

/-! ### The cost of a trade -/

/-- **Splitting a trade never makes it cheaper.** (It can cost a millionth more per piece, from rounding.) -/
theorem cost_split (c : Curve) (t : Nat) (n a b : Int) :
    cost c t n (a + b) ≤ cost c t n a + cost c t (n + a) b := by
  unfold cost
  rw [← area2_add c n a b, Int.mul_add]
  exact cdiv_add_le _ _

/-- The fee is never negative: what a player pays in all is at least the cost. -/
theorem fee_nonneg_pay (c : Curve) (t : Nat) (n s : Int) : cost c t n s ≤ pay c t n s := by
  unfold pay
  have := Int.natCast_nonneg (fee (cost c t n s))
  omega

/-- **Buy now, sell the same amount later (or at once): you never get back more than you paid**, even before
the fee. -/
theorem round_trip {c : Curve} {t t' : Nat} {n s : Int} (h : 0 < c.half) (ht : t ≤ t')
    (hn : 0 ≤ levelE c n) (hs : 0 ≤ s) : 0 ≤ cost c t n s + cost c t' (n + s) (-s) := by
  have hA := area2_nonneg hn hs
  have hb : (bleed c.half t' : Int) ≤ (bleed c.half t : Int) := Int.ofNat_le.mpr (bleed_antitone h ht)
  have hXY : (bleed c.half t' : Int) * area2 c n s ≤ (bleed c.half t : Int) * area2 c n s :=
    Int.mul_le_mul_of_nonneg_right hb hA
  unfold cost
  rw [area2_back, Int.mul_neg]
  generalize (bleed c.half t : Int) * area2 c n s = X at hXY ⊢
  generalize (bleed c.half t' : Int) * area2 c n s = Y at hXY ⊢
  unfold cdiv; rw [costDen_eq]; omega

/-! ### The price -/

theorem levelE_mono (c : Curve) {net net' : Int} (h : net ≤ net') : levelE c net ≤ levelE c net' := by
  unfold levelE
  have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg c.slope)
  omega

/-- **The price never passes 99**, whatever the time, at any position the line allows. -/
theorem price_le (c : Curve) (t : Nat) {net : Int} (h : allowed c net) : price c t net ≤ maxLevel := by
  have hb : (bleed c.half t : Int) ≤ (unit : Int) := Int.ofNat_le.mpr (bleed_le_unit c.half t)
  have h2 := Int.mul_le_mul hb h.2 h.1 (Int.natCast_nonneg unit)
  unfold price
  generalize (bleed c.half t : Int) * levelE c net = X at h2 ⊢
  simp only [unit, maxLevel] at h2 ⊢
  omega

/-- So trading alone can never take the price to 100: only a ruling does. -/
theorem price_lt_top (c : Curve) (t : Nat) {net : Int} (h : allowed c net) : price c t net < top := by
  have := price_le c t h
  simp only [maxLevel, top, unit] at this ⊢
  omega

/-- **Left alone, the price only falls.** -/
theorem price_antitone {c : Curve} {t t' : Nat} (net : Int) (h : 0 < c.half) (ht : t ≤ t') :
    price c t' net ≤ price c t net := by
  have hb : (bleed c.half t' : Int) ≤ (bleed c.half t : Int) := Int.ofNat_le.mpr (bleed_antitone h ht)
  unfold price
  apply Nat.div_le_div_right
  by_cases hl : levelE c net < 0
  · -- a negative level prices at zero at every time
    have e : ((bleed c.half t' : Int) * levelE c net).toNat = 0 :=
      Int.toNat_eq_zero.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega))
    rw [e]; exact Nat.zero_le _
  · exact Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_right hb (by omega))

/-- **Buying raises the price, selling lowers it.** -/
theorem price_mono (c : Curve) (t : Nat) {net net' : Int} (h : net ≤ net') : price c t net ≤ price c t net' := by
  unfold price
  apply Nat.div_le_div_right
  exact Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left (levelE_mono c h) (Int.natCast_nonneg _))

/-! ## Part 3: trading alone cannot take money from the house

The players as a whole start flat, are never net short, and trade in time order, with no ruling. Then what
they have paid in total, fees included, is never below zero: they have got back no more than they put in.

Why. Write `A n` for the area under the line from 0 to `n` (`area2 c 0 n`); it is at least 0 for `n ≥ 0`. A
trade from `n` to `n'` at a time when the bleed is `b` costs `b × (A n' − A n)`, rounded up. The bleed only
falls. So money put in early is put in at a high bleed and taken out later at a lower one. The induction
below carries exactly that: at any point, the bleed so far times the area the players hold, plus what they
have paid, is at least zero. -/

/-- Trades as (seconds since the market opened, size). Starting from the players' net position `net`, apply
them in order. `none` if a trade lands on a net position that is not allowed or is negative (the players as a
whole net short). Otherwise the total paid, fees included, and the final net position. -/
def run (c : Curve) : Int → List (Nat × Int) → Option (Int × Int)
  | net, [] => some (0, net)
  | net, (t, s) :: rest =>
    if 0 ≤ net + s ∧ allowed c (net + s) then
      (run c (net + s) rest).map (fun (paid, last) => (pay c t net s + paid, last))
    else none

/-- Times never go backwards. -/
def InOrder (trades : List (Nat × Int)) : Prop := trades.Pairwise (fun a b => a.1 ≤ b.1)

/-- The fees charged along a run of trades. -/
def fees (c : Curve) : Int → List (Nat × Int) → Int
  | _, [] => 0
  | net, (t, s) :: rest => (fee (cost c t net s) : Int) + fees c (net + s) rest

theorem fees_nonneg (c : Curve) : ∀ (trades : List (Nat × Int)) (net : Int), 0 ≤ fees c net trades
  | [], _ => Int.le_refl 0
  | (t, s) :: rest, net => by
    have := fees_nonneg c rest (net + s)
    have := Int.natCast_nonneg (fee (cost c t net s))
    unfold fees; omega

theorem levelE_zero_nonneg (c : Curve) : 0 ≤ levelE c 0 := by
  unfold levelE
  rw [Int.mul_zero, Int.add_zero]
  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- The area under the line from 0 to a non-negative position is not negative. -/
theorem area_from_zero_nonneg (c : Curve) {n : Int} (h : 0 ≤ n) : 0 ≤ area2 c 0 n :=
  area2_nonneg (levelE_zero_nonneg c) h

/-- One step of a run: what it checked, and what the rest of the run returned. -/
theorem run_cons {c : Curve} {net : Int} {t : Nat} {s : Int} {rest : List (Nat × Int)} {paid last : Int}
    (hr : run c net ((t, s) :: rest) = some (paid, last)) :
    0 ≤ net + s ∧ allowed c (net + s) ∧
      ∃ paid', run c (net + s) rest = some (paid', last) ∧ paid = pay c t net s + paid' := by
  unfold run at hr
  split at hr
  · rename_i hc
    cases hrest : run c (net + s) rest with
    | none => rw [hrest] at hr; cases hr
    | some r =>
      rw [hrest] at hr
      obtain ⟨p', l'⟩ := r
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨hc.1, hc.2, p', by rw [← hr.2], hr.1.symm⟩
  · cases hr

/-- The induction. From any non-negative position, with `B` at least the bleed at every trade still to come:
`B × (area held) + (what is paid from here on, less fees)` is at least zero. -/
theorem run_bound {c : Curve} (h : 0 < c.half) :
    ∀ (trades : List (Nat × Int)) (net : Int) (B : Nat) (paid last : Int),
      0 ≤ net → InOrder trades → (∀ x ∈ trades, bleed c.half x.1 ≤ B) →
      run c net trades = some (paid, last) →
      0 ≤ (B : Int) * area2 c 0 net + 2000000000000000000 * (paid - fees c net trades)
  | [], net, B, paid, last, hn, _, _, hr => by
    have hp : paid = 0 := by
      unfold run at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; exact hr.1.symm
    have hA := Int.mul_nonneg (Int.natCast_nonneg B) (area_from_zero_nonneg c hn)
    unfold fees; omega
  | (t, s) :: rest, net, B, paid, last, hn, ho, hB, hr => by
    obtain ⟨hns, _, paid', hrest, hpaid⟩ := run_cons hr
    have ho' := List.pairwise_cons.mp ho
    -- every later trade is at a bleed no higher than this one's
    have hlater : ∀ x ∈ rest, bleed c.half x.1 ≤ bleed c.half t :=
      fun x hx => bleed_antitone h (ho'.1 x hx)
    have ih := run_bound h rest (net + s) (bleed c.half t) paid' last hns ho'.2 hlater hrest
    -- this trade costs at least the bleed times the area it covers
    have hcost := le_cdiv_mul ((bleed c.half t : Int) * area2 c net s)
    -- and that area is the area held after, less the area held before
    have harea : area2 c net s = area2 c 0 (net + s) - area2 c 0 net := by
      have := area2_add c 0 net s
      rw [Int.zero_add] at this
      omega
    rw [harea, Int.mul_sub] at hcost
    -- the area held before was bought at a bleed of at most `B`
    have hb : (bleed c.half t : Int) ≤ (B : Int) := Int.ofNat_le.mpr (hB (t, s) List.mem_cons_self)
    have hheld := Int.mul_le_mul_of_nonneg_right hb (area_from_zero_nonneg c hn)
    have hfee : fees c net ((t, s) :: rest) = (fee (cost c t net s) : Int) + fees c (net + s) rest := rfl
    have hpay : pay c t net s = cost c t net s + (fee (cost c t net s) : Int) := rfl
    have hc : cost c t net s =
        cdiv ((bleed c.half t : Int) * area2 c 0 (net + s) - (bleed c.half t : Int) * area2 c 0 net)
          (2 * unit * unit * unit) := by
      unfold cost; rw [harea, Int.mul_sub]
    rw [hfee, hpaid, hpay, hc]
    generalize cdiv ((bleed c.half t : Int) * area2 c 0 (net + s) - (bleed c.half t : Int) * area2 c 0 net)
      (2 * unit * unit * unit) = k at hcost ⊢
    omega

/-- What the players have paid in all is at least the fees they were charged, whatever position they end
with. -/
theorem fees_le_paid {c : Curve} {trades : List (Nat × Int)} {paid last : Int}
    (h : 0 < c.half) (ho : InOrder trades) (hr : run c 0 trades = some (paid, last)) :
    fees c 0 trades ≤ paid := by
  have hb := run_bound h trades 0 unit paid last (Int.le_refl 0) ho
    (fun x _ => bleed_le_unit c.half x.1) hr
  rw [area2_zero, Int.mul_zero, Int.zero_add] at hb
  omega

/-- **Trading alone cannot take money from the house.** The players as a whole start flat, are never net
short, trade in time order and end flat, with no ruling. Then what they paid in total is at least zero: they
got back no more than they put in. -/
theorem no_extraction {c : Curve} {trades : List (Nat × Int)} {paid : Int}
    (h : 0 < c.half) (ho : InOrder trades) (hr : run c 0 trades = some (paid, 0)) : 0 ≤ paid :=
  Int.le_trans (fees_nonneg c trades 0) (fees_le_paid h ho hr)

/-- The same without ending flat: players who still hold a position have paid at least zero too. -/
theorem paid_nonneg {c : Curve} {trades : List (Nat × Int)} {paid last : Int}
    (h : 0 < c.half) (ho : InOrder trades) (hr : run c 0 trades = some (paid, last)) : 0 ≤ paid :=
  Int.le_trans (fees_nonneg c trades 0) (fees_le_paid h ho hr)

/-! ### The strict companion

The issue asks for: if at least one trade has nonzero size, `0 < paid`. **That is false as stated**, because a
trade can cost exactly zero, and the fee on zero is zero. Two examples that evaluate: -/

/-- A line that sits at zero: every trade is free. -/
example : run ⟨0, 0, 1⟩ 0 [(0, 1), (0, -1)] = some (0, 0) := by decide +kernel

/-- The example curve of `Soon/Rumor.lean`, twenty half-lives after it opened: the bleed has reached zero
(`unit / 2 ^ 20 = 0`), so a whole unit is bought and sold back for nothing. -/
example : bleed 86400 1728000 = 0 ∧
    run example15 0 [(1728000, 1000000), (1728000, -1000000)] = some (0, 0) := by decide +kernel

/-! What is true: the fee makes it strict as soon as one trade has a nonzero cost, and the first purchase
from flat has one whenever the line and the bleed are above zero. -/

/-- A nonzero cost carries a fee of at least one millionth. -/
theorem fee_pos {x : Int} (h : x ≠ 0) : 0 < fee x := by
  unfold fee
  have : 0 < x.natAbs := Int.natAbs_pos.mpr h
  omega

/-- Buying from flat costs something whenever the bleed and the opening level are above zero. -/
theorem cost_pos_of_buy {c : Curve} {t : Nat} {s : Int} (hb : 0 < bleed c.half t) (ho : 0 < c.opening)
    (hs : 0 < s) : 0 < cost c t 0 s := by
  have hA : 0 < area2 c 0 s := by
    rw [area2_eq_level]
    have hl : 0 < levelE c 0 := by
      unfold levelE
      rw [Int.mul_zero, Int.add_zero]
      exact Int.mul_pos (by omega) (by decide)
    have hsl : 0 ≤ (c.slope : Int) * s := Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hs)
    exact Int.mul_pos (by omega) hs
  have hX : 0 < (bleed c.half t : Int) * area2 c 0 s := Int.mul_pos (by omega) hA
  unfold cost
  generalize (bleed c.half t : Int) * area2 c 0 s = X at hX
  unfold cdiv; rw [costDen_eq]; omega

/-- **The strict form that holds.** If the run opens with a purchase while the bleed and the opening level are
above zero, the players end having paid more than zero: the fee on that purchase is never returned. -/
theorem no_extraction_strict {c : Curve} {t : Nat} {s : Int} {rest : List (Nat × Int)} {paid last : Int}
    (h : 0 < c.half) (ho : InOrder ((t, s) :: rest)) (hb : 0 < bleed c.half t) (hop : 0 < c.opening)
    (hs : 0 < s) (hr : run c 0 ((t, s) :: rest) = some (paid, last)) : 0 < paid := by
  have hf := fees_le_paid h ho hr
  have hfee : fees c 0 ((t, s) :: rest) = (fee (cost c t 0 s) : Int) + fees c (0 + s) rest := rfl
  have h1 : 0 < fee (cost c t 0 s) := fee_pos (by have := cost_pos_of_buy hb hop hs; omega)
  have h2 := fees_nonneg c rest (0 + s)
  omega

/-! ## Part 4: shorts, the mark, status -/

/-! ### Shorts are always covered -/

/-- For a short (or flat) position, the mark PnL only gets worse as the index rises. -/
theorem markPnl_short_antitone {pos : Int} (hp : pos ≤ 0) (entry : Nat) {o o' : Nat} (h : o ≤ o') :
    markPnl pos entry o' ≤ markPnl pos entry o := by
  unfold markPnl
  apply Int.tdiv_le_tdiv (by decide)
  exact Int.mul_le_mul_of_nonpos_right (by omega) hp

/-- **A short that is covered at 100 is worth something at every index up to 100.** So a ruling, which moves
the index to 100, can never leave a short owing: 100 is the worst case, and it was posted for. -/
theorem covered_everywhere {a : Account} (hp : a.pos ≤ 0) (hc : covered a) {o : Nat} (ho : o ≤ top) :
    0 ≤ equityAt o a := by
  have h := markPnl_short_antitone hp a.entry ho
  unfold covered equityAt at hc
  unfold equityAt
  omega

/-! ### The mark -/

/-- The mark never overshoots: after a step it is between where it was and the price. -/
theorem follow_between (mark target step : Nat) :
    min mark target ≤ follow mark target step ∧ follow mark target step ≤ max mark target := by
  unfold follow; split <;> omega

/-- **The mark moves at most `step`**, in either direction. One large trade cannot move it further, so it
cannot liquidate anyone by itself. -/
theorem follow_step (mark target step : Nat) :
    follow mark target step ≤ mark + step ∧ mark ≤ follow mark target step + step := by
  unfold follow; split <;> omega

/-- When the price is within one step, the mark lands on it. -/
theorem follow_reaches {mark target step : Nat} (h : max mark target - min mark target ≤ step) :
    follow mark target step = target := by
  unfold follow; split <;> omega

/-! ### Status -/

/-- **A market that is no longer live never changes.** -/
theorem touch_not_live {m : Market} (h : m.status ≠ .live) (now : Nat) (net : Int) : touch m now net = m := by
  unfold touch
  cases hs : m.status with
  | live => exact absurd hs h
  | real => rfl
  | faded => rfl

/-- **And it never becomes live again.** -/
theorem touch_status (m : Market) (now : Nat) (net : Int) : (touch m now net).status = .live → m.status = .live := by
  intro h
  cases hs : m.status with
  | live => rfl
  | real => rw [touch_not_live (by rw [hs]; decide)] at h; rw [hs] at h; exact h
  | faded => rw [touch_not_live (by rw [hs]; decide)] at h; rw [hs] at h; exact h

/-- A market ruled real settles at 100. -/
theorem ruleReal_settles {m m' : Market} (h : ruleReal m = some m') : settleAt m' = some top := by
  unfold ruleReal at h
  cases hs : m.status with
  | live => rw [hs] at h; cases h; rfl
  | real => rw [hs] at h; cases h
  | faded => rw [hs] at h; cases h

/-- A market has a settlement price exactly when it is no longer live. -/
theorem settleAt_none_iff (m : Market) : settleAt m = none ↔ m.status = .live := by
  unfold settleAt
  cases m.status <;> simp

/-- **While live, the mark stays below 100** if it started there and the position is one the line allows. Only
a ruling puts the mark at 100. -/
theorem touch_mark_lt_top {m : Market} {now : Nat} {net : Int} (hm : m.mark < top) (ha : allowed m.curve net) :
    (touch m now net).mark < top := by
  cases hs : m.status with
  | live =>
    have hp : priceAt m now net < top := price_lt_top m.curve (now - m.openedAt) ha
    have hf := (follow_between m.mark (priceAt m now net) (markRate * (now - m.markAt))).2
    have e : (touch m now net).mark = follow m.mark (priceAt m now net) (markRate * (now - m.markAt)) := by
      unfold touch; rw [hs]
    rw [e]; omega
  | real => rw [touch_not_live (by rw [hs]; decide)]; exact hm
  | faded => rw [touch_not_live (by rw [hs]; decide)]; exact hm

/-! ### Something the theorems above do not rule out

A market that fades settles at the mark, and the mark trails the price by design. So the settlement price of a
faded market can be far above the price that faded it. Here the players sell the example curve down to 0.5 the
moment it opens: it fades at once and settles at 15, where the mark still is. This is a fact about `touch` and
`settleAt` as written, not a failed theorem; whether it is wanted is a design question. -/
example : priceAt (openMarket example15 0) 0 (-1812500000) = fadedAt ∧
    (touch (openMarket example15 0) 0 (-1812500000)).status = .faded ∧
    settleAt (touch (openMarket example15 0) 0 (-1812500000)) = some 15000000 := by decide +kernel

/-! ## Part 5: sizes

How large each intermediate of `price` and `cost` can get, for the on-chain version, where arithmetic has to
fit in fixed-width words. The bounds on the inputs are the issue's: the opening level at most `maxLevel`, the
slope at most `unit` (one point per whole unit), positions and trade sizes at most `10^13` either way (ten
million whole units), any time.

The summary, each line a theorem below:

| value | largest absolute value | fits |
|---|---|---|
| `levelE` | 10,000,099 × 10^12 (about 1.0 × 10^19) | not a signed 64-bit word; 128 |
| `bleed × levelE` | about 1.0 × 10^25 | signed 128 |
| `area2` | about 3.0 × 10^32 | signed 128 |
| `bleed × area2` | about 3.0 × 10^38, and it is reached | **not** signed 128 (2^127 is about 1.7 × 10^38) |
| `cost` | about 1.5 × 10^20 | not 64; 128 |
| `area2`, both ends allowed | 1.98 × 10^27 | signed 128 |
| `bleed × area2`, both ends allowed | 1.98 × 10^33 | signed 128 |
| `cost`, both ends allowed | 9.9 × 10^14 | signed 64 |

So `cost` as written overflows a signed 128-bit word on inputs within the stated bounds, but not on any trade
whose two ends the line allows, which is every trade `run` accepts. `costStaged` at the end is an order of
operations that fits on all inputs within the bounds, at a rounding cost of at most one millionth. -/

/-- The bounds on a curve. -/
structure Sized (c : Curve) : Prop where
  opening : c.opening ≤ maxLevel
  slope : c.slope ≤ unit

/-- A position or a trade size of at most ten million whole units either way. -/
def Small (x : Int) : Prop := -10000000000000 ≤ x ∧ x ≤ 10000000000000

private theorem mul_bound_nonneg {a b A B : Int} (h : 0 ≤ a) (ha : a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hB : 0 ≤ B := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hb.2 h
  have h2 := Int.mul_le_mul_of_nonneg_right ha hB
  have h3 := Int.mul_le_mul_of_nonneg_left hb.1 h
  rw [Int.mul_neg] at h3
  omega

/-- The product of two bounded numbers is bounded by the product of the bounds. -/
theorem mul_bound {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  rcases Int.le_total 0 a with h | h
  · exact mul_bound_nonneg h ha.2 hb
  · have h' := mul_bound_nonneg (a := -a) (A := A) (by omega) (by omega) hb
    have e : a * b = -(-a * b) := by rw [Int.neg_mul, Int.neg_neg]
    omega

/-- The level: about `1.0 × 10^19` at most. Its magnitude fits 64 bits unsigned, but not a signed 64-bit word
(`2^63` is about `9.2 × 10^18`). -/
theorem levelE_bound {c : Curve} (hc : Sized c) {net : Int} (hn : Small net) :
    -10000099000000000000 ≤ levelE c net ∧ levelE c net ≤ 10000099000000000000 := by
  have ho := hc.opening; have hs := hc.slope
  simp only [maxLevel, unit] at ho hs
  have h := mul_bound (a := (c.slope : Int)) (A := 1000000) (by omega) hn
  unfold levelE
  simp only [unit]
  omega

/-- `bleed × levelE`, the numerator of the price: about `1.0 × 10^25` at most. Fits a signed 128-bit word. -/
theorem bleed_levelE_bound {c : Curve} (hc : Sized c) (t : Nat) {net : Int} (hn : Small net) :
    -10000099000000000000000000 ≤ (bleed c.half t : Int) * levelE c net ∧
      (bleed c.half t : Int) * levelE c net ≤ 10000099000000000000000000 := by
  have hb := bleed_le_unit c.half t
  simp only [unit] at hb
  have h := mul_bound (a := (bleed c.half t : Int)) (A := 1000000) (by omega) (levelE_bound hc hn)
  omega

/-- `area2`: about `3.0 × 10^32` at most. Fits a signed 128-bit word. -/
theorem area2_bound {c : Curve} (hc : Sized c) {net size : Int} (hn : Small net) (hs : Small size) :
    -300001980000000000000000000000000 ≤ area2 c net size ∧
      area2 c net size ≤ 300001980000000000000000000000000 := by
  have ho := hc.opening; have hsl := hc.slope
  simp only [maxLevel, unit] at ho hsl
  unfold Small at hn hs
  have h1 := mul_bound (a := (c.slope : Int)) (A := 1000000) (b := 2 * net + size) (B := 30000000000000)
    (by omega) (by omega)
  have h2 := mul_bound (a := 2 * (c.opening : Int) * 1000000 + (c.slope : Int) * (2 * net + size))
    (A := 30000198000000000000) (b := size) (B := 10000000000000) (by omega) hs
  have du : ((unit : Nat) : Int) = 1000000 := by decide
  unfold area2
  rw [du]
  omega

/-- `bleed × area2`, the numerator of the cost: about `3.0 × 10^38` at most. -/
theorem bleed_area2_bound {c : Curve} (hc : Sized c) (t : Nat) {net size : Int} (hn : Small net)
    (hs : Small size) :
    -300001980000000000000000000000000000000 ≤ (bleed c.half t : Int) * area2 c net size ∧
      (bleed c.half t : Int) * area2 c net size ≤ 300001980000000000000000000000000000000 := by
  have hb := bleed_le_unit c.half t
  simp only [unit] at hb
  have h := mul_bound (a := (bleed c.half t : Int)) (A := 1000000) (by omega) (area2_bound hc hn hs)
  omega

/-- **That bound is reached, and it is past a signed 128-bit word.** The largest curve, the largest position
and the largest purchase, at the moment the market opens. (It is below `2^128`, so the magnitude alone fits
128 bits unsigned.) -/
example :
    (bleed 86400 0 : Int) * area2 ⟨maxLevel, unit, 86400⟩ 10000000000000 10000000000000
      = 300001980000000000000000000000000000000 ∧
    (2 : Int) ^ 127 < 300001980000000000000000000000000000000 ∧
    (300001980000000000000000000000000000000 : Int) < 2 ^ 128 := by decide +kernel

/-- What each bound is measured against. -/
example : (2 : Int) ^ 63 < 10000099000000000000 ∧ (10000099000000000000 : Int) < 2 ^ 64 ∧
    (10000099000000000000000000 : Int) < 2 ^ 127 ∧
    (300001980000000000000000000000000 : Int) < 2 ^ 127 := by decide +kernel

/-! ### With both ends of the trade allowed

Every trade `run` accepts lands on an allowed position. If it also starts from one, the area is far smaller,
and `bleed × area2` fits a signed 128-bit word with room to spare. -/

/-- The area as the two end levels: `(level before + level after) × size`. -/
theorem area2_eq_ends (c : Curve) (n s : Int) : area2 c n s = (levelE c n + levelE c (n + s)) * s := by
  rw [area2_eq_level]
  congr 1
  unfold levelE
  simp only [Int.mul_add]
  omega

/-- `area2` when both ends are allowed: `1.98 × 10^27` at most. -/
theorem area2_bound_allowed {c : Curve} {net size : Int} (h1 : allowed c net) (h2 : allowed c (net + size))
    (hs : Small size) :
    -1980000000000000000000000000 ≤ area2 c net size ∧ area2 c net size ≤ 1980000000000000000000000000 := by
  unfold allowed at h1 h2
  simp only [maxLevel, unit] at h1 h2
  have h := mul_bound (a := levelE c net + levelE c (net + size)) (A := 198000000000000) (by omega) hs
  rw [area2_eq_ends]
  omega

/-- `bleed × area2` when both ends are allowed: `1.98 × 10^33` at most. Fits a signed 128-bit word. -/
theorem bleed_area2_bound_allowed {c : Curve} (t : Nat) {net size : Int} (h1 : allowed c net)
    (h2 : allowed c (net + size)) (hs : Small size) :
    -1980000000000000000000000000000000 ≤ (bleed c.half t : Int) * area2 c net size ∧
      (bleed c.half t : Int) * area2 c net size ≤ 1980000000000000000000000000000000 := by
  have hb := bleed_le_unit c.half t
  simp only [unit] at hb
  have h := mul_bound (a := (bleed c.half t : Int)) (A := 1000000) (by omega) (area2_bound_allowed h1 h2 hs)
  omega

example : (1980000000000000000000000000000000 : Int) < 2 ^ 127 := by decide +kernel

/-- The cost itself when both ends are allowed: under a billion USDC (`9.9 × 10^14` millionths), so the
result fits a signed 64-bit word. -/
theorem cost_bound_allowed {c : Curve} (t : Nat) {net size : Int} (h1 : allowed c net)
    (h2 : allowed c (net + size)) (hs : Small size) :
    -990000000000000 ≤ cost c t net size ∧ cost c t net size ≤ 990000000000000 := by
  have h := bleed_area2_bound_allowed t h1 h2 hs
  unfold cost
  generalize (bleed c.half t : Int) * area2 c net size = X at h ⊢
  unfold cdiv; rw [costDen_eq]; omega

/-- The cost at the full bounds: about `1.5 × 10^20` millionths at most, which does not fit a 64-bit word. -/
theorem cost_bound {c : Curve} (hc : Sized c) (t : Nat) {net size : Int} (hn : Small net) (hs : Small size) :
    -150000990000000000000 ≤ cost c t net size ∧ cost c t net size ≤ 150000990000000000000 := by
  have h := bleed_area2_bound hc t hn hs
  unfold cost
  generalize (bleed c.half t : Int) * area2 c net size = X at h ⊢
  unfold cdiv; rw [costDen_eq]; omega

/-! ### A proposal: divide once before multiplying by the bleed

Not a change to `cost`. If the on-chain version must take inputs up to the full bounds, this order of
operations keeps every intermediate inside a signed 128-bit word: round the area up to whole millionths
first, then multiply by the bleed. It is never cheaper for the player than `cost`, and at most one millionth
of a USDC dearer. -/

/-- The cost with the area divided by `unit` first. -/
def costStaged (c : Curve) (t : Nat) (net size : Int) : Int :=
  cdiv ((bleed c.half t : Int) * cdiv (area2 c net size) unit) (2 * unit * unit)

/-- **The staged cost is the cost, or one millionth more.** -/
theorem costStaged_close (c : Curve) (t : Nat) (net size : Int) :
    cost c t net size ≤ costStaged c t net size ∧ costStaged c t net size ≤ cost c t net size + 1 := by
  have hb := bleed_le_unit c.half t
  simp only [unit] at hb
  have hb0 := Int.natCast_nonneg (bleed c.half t)
  have d1 : ((unit : Nat) : Int) = 1000000 := by decide
  have d2 : ((2 * unit * unit : Nat) : Int) = 2000000000000 := by decide
  unfold cost costStaged
  generalize area2 c net size = A
  -- the area rounded up to whole millionths: `A ≤ 10^6 × a1 ≤ A + 999999`
  have ha : A ≤ 1000000 * cdiv A unit ∧ 1000000 * cdiv A unit ≤ A + 999999 := by
    unfold cdiv; rw [d1]; omega
  generalize cdiv A unit = a1 at ha ⊢
  -- times the bleed
  have h1 := Int.mul_le_mul_of_nonneg_left ha.1 hb0
  have h2 := Int.mul_le_mul_of_nonneg_left ha.2 hb0
  rw [Int.mul_left_comm] at h1 h2
  rw [Int.mul_add] at h2
  generalize (bleed c.half t : Int) * A = X at h1 h2 ⊢
  generalize (bleed c.half t : Int) * a1 = Y at h1 h2 ⊢
  unfold cdiv; rw [costDen_eq, d2]
  omega

/-- The staged cost's own intermediates, at the full bounds: the area in whole millionths is about
`3.0 × 10^26` at most, and times the bleed about `3.0 × 10^32`. Both fit a signed 128-bit word. -/
theorem costStaged_fits {c : Curve} (hc : Sized c) (t : Nat) {net size : Int} (hn : Small net)
    (hs : Small size) :
    (-300001980000000000000000000 ≤ cdiv (area2 c net size) unit ∧
      cdiv (area2 c net size) unit ≤ 300001980000000000000000000) ∧
    (-300001980000000000000000000000000 ≤ (bleed c.half t : Int) * cdiv (area2 c net size) unit ∧
      (bleed c.half t : Int) * cdiv (area2 c net size) unit ≤ 300001980000000000000000000000000) := by
  have hA := area2_bound hc hn hs
  have d1 : ((unit : Nat) : Int) = 1000000 := by decide
  have ha : -300001980000000000000000000 ≤ cdiv (area2 c net size) unit ∧
      cdiv (area2 c net size) unit ≤ 300001980000000000000000000 := by
    unfold cdiv; rw [d1]; omega
  have hb := bleed_le_unit c.half t
  simp only [unit] at hb
  have h := mul_bound (a := (bleed c.half t : Int)) (A := 1000000) (by omega) ha
  exact ⟨ha, by omega⟩

/-! ## L10 part 2: a live market is not free to trade

The bleed reaches exactly zero after twenty half-lives, and at zero every trade is free (the counterexample
in part 3 above). The game never gets there: a market fades when its price is at or below 0.5, and a price
above 0.5 needs a bleed above zero. -/

/-- `touch` never changes the line or the opening time. -/
theorem touch_curve (m : Market) (now : Nat) (net : Int) :
    (touch m now net).curve = m.curve ∧ (touch m now net).openedAt = m.openedAt := by
  unfold touch
  cases m.status <;> exact ⟨rfl, rfl⟩

/-- **A market that is live after `touch` has a price above 0.5.** -/
theorem touch_live_price {m : Market} {now : Nat} {net : Int} (h : (touch m now net).status = .live) :
    fadedAt < priceAt m now net := by
  have hl := touch_status m now net h
  by_cases hp : priceAt m now net ≤ fadedAt
  · have hf : (touch m now net).status = .faded := by simp [touch, hl, hp]
    rw [hf] at h; cases h
  · omega

/-- A price above zero needs a bleed above zero and a level above zero. -/
theorem price_pos {c : Curve} {t : Nat} {net : Int} (h : 0 < price c t net) :
    0 < bleed c.half t ∧ 0 < levelE c net := by
  unfold price at h
  simp only [unit] at h
  constructor
  · rcases Nat.eq_zero_or_pos (bleed c.half t) with hb | hb
    · rw [hb] at h; simp at h
    · exact hb
  · rcases Int.lt_or_le 0 (levelE c net) with hL | hL
    · exact hL
    · have hX : (bleed c.half t : Int) * levelE c net ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_left hL (Int.natCast_nonneg (bleed c.half t))
        simpa using this
      generalize (bleed c.half t : Int) * levelE c net = X at h hX
      omega

/-- **A live, just-synced market has a bleed above zero**: the hypothesis `no_extraction_strict` needs. -/
theorem touch_live_bleed {m : Market} {now : Nat} {net : Int} (h : (touch m now net).status = .live) :
    0 < bleed m.curve.half (now - m.openedAt) := by
  have hp := touch_live_price h
  exact (price_pos (c := m.curve) (t := now - m.openedAt) (net := net) (by unfold priceAt at hp; omega)).1

/-- And its line is above zero where the players stand. -/
theorem touch_live_level {m : Market} {now : Nat} {net : Int} (h : (touch m now net).status = .live) :
    0 < levelE m.curve net := by
  have hp := touch_live_price h
  exact (price_pos (c := m.curve) (t := now - m.openedAt) (net := net) (by unfold priceAt at hp; omega)).2

/-- How far above zero: while the players' net position is on the line (a level of at most 99), a price above
0.5 needs more than 0.5 / 99 of the line left, so the bleed is above 0.00505. Twenty half-lives are never
reached: this is less than eight. -/
theorem touch_live_bleed_floor {m : Market} {now : Nat} {net : Int} (h : (touch m now net).status = .live)
    (ha : allowed m.curve net) : 5050 < bleed m.curve.half (now - m.openedAt) := by
  have hp := touch_live_price h
  unfold priceAt price at hp
  obtain ⟨_, hmax⟩ := ha
  have hX := Int.mul_le_mul_of_nonneg_left hmax (Int.natCast_nonneg (bleed m.curve.half (now - m.openedAt)))
  simp only [unit, fadedAt, maxLevel] at hp hX
  generalize (bleed m.curve.half (now - m.openedAt) : Int) * levelE m.curve net = X at hp hX
  omega

/-- A purchase costs more than zero wherever the bleed and the level are above zero. -/
theorem cost_pos {c : Curve} {t : Nat} {n s : Int} (hb : 0 < bleed c.half t) (hl : 0 < levelE c n)
    (hs : 0 < s) : 0 < cost c t n s := by
  have hA : 0 < area2 c n s := by
    rw [area2_eq_ends]
    have := levelE_mono c (show n ≤ n + s by omega)
    exact Int.mul_pos (by omega) hs
  have hX : 0 < (bleed c.half t : Int) * area2 c n s := Int.mul_pos (by omega) hA
  unfold cost
  generalize (bleed c.half t : Int) * area2 c n s = X at hX
  unfold cdiv; rw [costDen_eq]; omega

/-- **A live market is not free to trade.** In a market that is live after `touch`, every purchase, of any
size and from wherever the players stand, costs more than zero and carries a fee of at least a millionth. -/
theorem live_buy_costs {m : Market} {now : Nat} {net s : Int} (h : (touch m now net).status = .live)
    (hs : 0 < s) :
    0 < cost m.curve (now - m.openedAt) net s ∧ 0 < fee (cost m.curve (now - m.openedAt) net s) := by
  have hc := cost_pos (touch_live_bleed h) (touch_live_level h) hs
  exact ⟨hc, fee_pos (by omega)⟩

/-- `no_extraction_strict` for the game's case: a run that opens with a purchase in a market that is live
after `touch` at that moment, on a line that opens above zero, ends with more than zero paid. -/
theorem no_extraction_live {m : Market} {now : Nat} {net s : Int} {rest : List (Nat × Int)} {paid last : Int}
    (hh : 0 < m.curve.half) (hl : (touch m now net).status = .live) (hop : 0 < m.curve.opening)
    (ho : InOrder ((now - m.openedAt, s) :: rest)) (hs : 0 < s)
    (hr : run m.curve 0 ((now - m.openedAt, s) :: rest) = some (paid, last)) : 0 < paid :=
  no_extraction_strict hh ho (touch_live_bleed hl) hop hs hr

/-- The floor is close to exact: at 0.0051 of the line a level of 99 still prices above 0.5, and at 0.00505
it does not. -/
example : fadedAt < price ⟨99 * unit, 0, 1⟩ 0 0 * 5100 / unit ∧ price ⟨99 * unit, 0, 1⟩ 0 0 * 5050 / unit ≤ fadedAt := by
  decide +kernel

/-! ## The floor under the shorts

Issue #133. `underFloor` is what the game refuses. These are the facts about one trade; the game-level
theorem, over any sequence of trades, is `Soon.RumorGame.selling_cannot_fade`. -/

/-- The floor (2.0) is above the level a market fades at (0.5). -/
theorem shortFloor_above_faded : fadedAt < shortFloor := by decide

/-- A purchase is never under the floor. -/
theorem buy_not_underFloor (c : Curve) (t : Nat) (net : Int) {size : Int} (h : 0 ≤ size) :
    ¬ underFloor c t net size := fun hu => absurd hu.1 (by omega)

/-- **A long can always close.** A sale that leaves the players' net position at or above zero is never under
the floor, at any time, on any line, however low the price is. -/
theorem close_not_underFloor (c : Curve) (t : Nat) {net size : Int} (h : 0 ≤ net + size) :
    ¬ underFloor c t net size := fun hu => absurd hu.2.1 (by omega)

/-- **One trade that is not under the floor cannot take the price to 0.5.** If the price at net zero and the
price now are both above `fadedAt`, so is the price after the trade: a purchase raises the price; a sale that
leaves the players flat or long leaves it at or above the price at net zero; any other sale that is not
refused leaves it at or above `shortFloor`. -/
theorem floor_keeps_above {c : Curve} {t : Nat} {net size : Int} (h0 : fadedAt < price c t 0)
    (h1 : fadedAt < price c t net) (hf : ¬ underFloor c t net size) : fadedAt < price c t (net + size) := by
  by_cases hs : 0 ≤ size
  · exact Nat.lt_of_lt_of_le h1 (price_mono c t (by omega))
  · by_cases hn : 0 ≤ net + size
    · exact Nat.lt_of_lt_of_le h0 (price_mono c t hn)
    · have hp : ¬ price c t (net + size) < shortFloor := fun hp => hf ⟨by omega, by omega, hp⟩
      have := shortFloor_above_faded
      omega

/-! ### What a liquidation may sell (issue #152) -/

/-- **Whatever `sellable` returns, a sale of that size is not under the floor.** -/
theorem sellable_ok (c : Curve) (t : Nat) (net q : Int) : ¬ underFloor c t net (-(sellable c t net q)) := by
  unfold sellable
  split
  · assumption
  · split
    · assumption
    · exact fun hu => absurd hu.1 (by omega)

/-- A sale that is not under the floor is let through whole. -/
theorem sellable_of_not_under {c : Curve} {t : Nat} {net q : Int} (h : ¬ underFloor c t net (-q)) :
    sellable c t net q = q := by
  simp [sellable, h]

/-- `sellable` is between nothing and the whole position. -/
theorem sellable_bounds (c : Curve) (t : Nat) (net : Int) {q : Int} (hq : 0 ≤ q) :
    0 ≤ sellable c t net q ∧ sellable c t net q ≤ q := by
  have hs : 0 ≤ sellTo c t net q ∧ sellTo c t net q ≤ q := by
    unfold sellTo; simp only; omega
  unfold sellable
  split
  · omega
  · split <;> omega


end Soon.Rumor
