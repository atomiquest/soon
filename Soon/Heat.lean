/-!
# S👀N heat markets

A market tracks one rumor. It starts uninitialized: `init` makes it live at heat 0, once. Its price is the
rumor's heat index, posted by an oracle while the rumor is live. A rumor ends one of three ways: an official confirmation doubles the index, an official denial cuts it to a
fifth, or the heat dies and the market is delisted at its last index. After any of these, nothing moves it.
-/

namespace Soon

inductive Status where
  | uninit | live | confirmed | denied | delisted
deriving Repr, DecidableEq

/-- The status word the on-chain market account stores (`Program.lean`). An account that was only allocated
is all zeros, and zero is `uninit`: a market is live only after `init` wrote 1. -/
def Status.code : Status → Nat
  | .uninit => 0 | .live => 1 | .confirmed => 2 | .denied => 3 | .delisted => 4

structure Market where
  heat : Nat
  status : Status
  /-- Slots since the source post was listed. -/
  age : Nat
deriving Repr, DecidableEq

def confirmMul : Nat := 2
def denyDiv : Nat := 5
/-- Roughly one hour of 400 ms slots. -/
def youngSlots : Nat := 9000

/-- Make an uninitialized market live at heat 0. Refused for any other status, so it happens once. -/
def init (m : Market) : Option Market :=
  if m.status = .uninit then some { m with heat := 0, status := .live } else none

def post (m : Market) (heat : Nat) : Option Market :=
  if m.status = .live then some { m with heat := heat } else none

def confirm (m : Market) : Option Market :=
  if m.status = .live then some { m with heat := m.heat * confirmMul, status := .confirmed } else none

def deny (m : Market) : Option Market :=
  if m.status = .live then some { m with heat := m.heat / denyDiv, status := .denied } else none

def delist (m : Market) : Option Market :=
  if m.status = .live then some { m with status := .delisted } else none

/-- Initial margin: 5x at most, and 2x while a rumor is under an hour old, so whoever posted it cannot
pile in with leverage before anyone else has seen it. -/
def initialMarginBps (m : Market) : Nat := if m.age < youngSlots then 5000 else 2000

theorem confirm_doubles {m m' : Market} (h : confirm m = some m') :
    m'.heat = 2 * m.heat ∧ m'.status = .confirmed := by
  unfold confirm at h; split at h <;> cases h; simp [confirmMul]; omega

theorem deny_slashes {m m' : Market} (h : deny m = some m') :
    5 * m'.heat ≤ m.heat ∧ m'.status = .denied := by
  unfold deny at h; split at h <;> cases h; simp [denyDiv]; omega

/-- Two statuses never share a status word, and only `uninit` is stored as zero. -/
theorem code_injective {a b : Status} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem code_zero_iff (a : Status) : a.code = 0 ↔ a = .uninit := by
  cases a <;> simp [Status.code]

/-- `init` succeeds only on an uninitialized market, and leaves it live at heat 0 with its age untouched. -/
theorem init_live {m m' : Market} (h : init m = some m') :
    m.status = .uninit ∧ m'.heat = 0 ∧ m'.status = .live ∧ m'.age = m.age := by
  unfold init at h; split at h <;> cases h; simp_all

/-- A market is initialized at most once: after a successful `init`, and after anything that follows it,
`init` is refused. -/
theorem init_once {m : Market} (h : m.status ≠ .uninit) : init m = none := by
  simp [init, h]

theorem init_twice {m m' : Market} (h : init m = some m') : init m' = none := by
  apply init_once; rw [(init_live h).2.2.1]; decide

/-- A market that is not live does not move: no post, confirmation, denial or delisting changes a settled
market, or one that was never initialized. -/
theorem settled_is_final {m : Market} (h : m.status ≠ .live) (heat : Nat) :
    post m heat = none ∧ confirm m = none ∧ deny m = none ∧ delist m = none := by
  simp [post, confirm, deny, delist, h]

/-- Leverage never exceeds 5x, and never 2x on a young rumor. -/
theorem margin_floor (m : Market) :
    2000 ≤ initialMarginBps m ∧ (m.age < youngSlots → initialMarginBps m = 5000) := by
  unfold initialMarginBps; split <;> simp_all

end Soon
