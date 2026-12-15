import Lean.Data.Json
import Soon

/-!
# soon-perp: the SOON index game as a command-line process

Reads one JSON command per line on standard input and writes one JSON reply per line on standard output. It
holds a `Soon.RumorGame.Game` and changes it only by calling the functions in `Soon/`; there is no accounting
in this file. A refused command replies `{"ok":false,...}` and leaves the state as it was.

The process has no clock and no storage. Every command that depends on time carries `now` (seconds), so the
same commands always give the same state: to restore a game, replay its accepted commands.

Before a command acts on a market it brings that market up to `now` (`syncG`: the mark follows the price, the
market fades if the price is at or below 0.5). `tick` does that for every market, liquidates longs under
maintenance margin and settles the markets that have faded.

What is proven is the functions this file calls. This file itself (parsing, printing, the loops) is tested by
`tests/perp/`, not proven. Every reply to a state-changing command reports `conserved`, computed from the
state, not assumed.
-/

open Lean Soon Soon.RumorGame

namespace SoonPerp

def nat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def int (j : Json) (k : String) : Except String Int := j.getObjValAs? Int k
def natOr (j : Json) (k : String) (d : Nat) : Nat := (j.getObjValAs? Nat k).toOption.getD d

/-- `Conserved`, computed. -/
def conservedNow (g : Game) : Bool := g.wallets.sum + vaults g.tables + g.burned == g.minted

/-- How far a table's engine is from its balance sheet at index `o`, in millionths of a play USDC. Each
account's mark is rounded toward zero by itself, so a few millionths of dust per account are normal. -/
def drift (e : Engine) (o : Nat) : Int :=
  (e.vault : Int) + e.lossAccum - (sumOf (equityAt o) e.accounts + e.insurance)

def statusName : Rumor.Status → String
  | .live => "live"
  | .real => "real"
  | .faded => "faded"

def accountJson (a : Account) (o : Nat) : Json :=
  Json.mkObj [("capital", toJson a.capital), ("pnl", toJson a.pnl), ("pos", toJson a.pos),
    ("entry", toJson a.entry), ("equity", toJson (equityAt o a)),
    ("equity_at_100", toJson (equityAt Rumor.top a))]

def tableJson (k : Nat) (t : Table) (now : Nat) : Json :=
  let o := t.market.mark
  let c := t.market.curve
  let seats := (t.seats.zip (t.engine.accounts.drop 1)).map (fun (p, a) =>
    (accountJson a o).setObjVal! "player" (toJson p))
  Json.mkObj [("market", toJson k), ("opened_at", toJson t.market.openedAt),
    ("status", toJson (statusName t.market.status)), ("settled", toJson t.settled),
    ("price", toJson (priceNow t now)), ("mark", toJson o),
    ("opening", toJson c.opening), ("slope", toJson c.slope), ("half", toJson c.half),
    ("bleed", toJson (Rumor.bleed c.half (now - t.market.openedAt))), ("net", toJson (net t)),
    ("vault", toJson t.engine.vault), ("loss_accum", toJson t.engine.lossAccum),
    ("drift", toJson (drift t.engine o)),
    ("house", (t.engine.accounts[0]?.map (accountJson · o)).getD Json.null), ("seats", Json.arr seats.toArray)]

def tables (g : Game) (now : Nat) : List Json :=
  (List.range g.tables.length).filterMap (fun k => g.tables[k]?.map (tableJson k · now))

def leaderboard (g : Game) : List Json :=
  let rows := (List.range g.wallets.length).map (fun p => (p, worth g p))
  let sorted := rows.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  sorted.toList.map (fun (p, w) => Json.mkObj [("player", toJson p), ("worth", toJson w)])

def ok (g : Game) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("ok", toJson true)] ++ extra ++ [("conserved", toJson (conservedNow g))])

def refused (why : String) : Json := Json.mkObj [("ok", toJson false), ("error", toJson why)]

def seatJson (g : Game) (p k : Nat) : Json :=
  match g.tables[k]? with
  | none => Json.null
  | some t =>
    match seatOf t p with
    | none => Json.null
    | some i => (t.engine.accounts[i]?.map (accountJson · t.market.mark)).getD Json.null

/-- Bring table `k` up to `now` if it is not settled; otherwise leave the game as it is. -/
def synced (g : Game) (now k : Nat) : Game := (syncG g now k).getD g

/-- Liquidate every long seat of table `k` that is under maintenance margin. Returns the players liquidated. -/
def sweep (g : Game) (now k : Nat) : Game × List Nat :=
  match g.tables[k]? with
  | none => (g, [])
  | some t =>
    (List.range t.seats.length).foldl (fun (g, done) j =>
      match liquidateG g now k (j + 1) with
      | some g' => (g', done ++ [t.seats[j]?.getD 0])
      | none => (g, done)) (g, [])

/-- One market's part of a tick: sync, liquidate, and settle if it has faded. -/
def tickOne (g : Game) (now k : Nat) : Game × Json :=
  let g1 := synced g now k
  let (g2, liq) := sweep g1 now k
  let (g3, faded) := match fadeG g2 k with
    | some g' => (g', true)
    | none => (g2, false)
  (g3, Json.mkObj [("market", toJson k), ("liquidated", toJson liq), ("faded", toJson faded),
    ("mark", toJson ((g2.tables[k]?.map (·.market.mark)).getD 0))])

/-- Apply one command. Returns the new state and the reply. -/
def step (g : Game) (j : Json) : Except String (Game × Json) := do
  let cmd ← j.getObjValAs? String "cmd"
  -- `from` is the state the command was tried on (after syncing); a refusal keeps the original state.
  let step1 (r : Option Game) (extra : Game → List (String × Json)) : Game × Json :=
    match r with
    | some g' => (g', ok g' (extra g'))
    | none => (g, refused "refused")
  let markOf (g' : Game) (k : Nat) : Nat := (g'.tables[k]?.map (·.market.mark)).getD 0
  let priceOf (g' : Game) (k now : Nat) : Nat := (g'.tables[k]?.map (priceNow · now)).getD 0
  match cmd with
  | "add_player" =>
    let g' := addPlayer g
    return (g', ok g' [("player", toJson g.wallets.length)])
  | "open_market" =>
    let now ← nat j "now"
    let c : Rumor.Curve := ⟨← nat j "opening", natOr j "slope" 8000, natOr j "half" 86400⟩
    if c.half = 0 ∨ c.opening = 0 ∨ Rumor.maxLevel < c.opening then return (g, refused "bad curve") else
    return step1 (openTable g now c (← nat j "spotter"))
      (fun g' => [("market", toJson g.tables.length), ("price", toJson (priceOf g' g.tables.length now))])
  | "tick" =>
    let now ← nat j "now"
    let (g', rows) := (List.range g.tables.length).foldl (fun (g, rows) k =>
      match g.tables[k]? with
      | some t => if t.settled then (g, rows) else let (g', r) := tickOne g now k; (g', rows ++ [r])
      | none => (g, rows)) (g, [])
    return (g', ok g' [("markets", Json.arr rows.toArray), ("wallets", toJson g'.wallets)])
  | "quote" =>
    let now ← nat j "now"; let k ← nat j "market"; let size ← int j "size"
    match (synced g now k).tables[k]? with
    | none => return (g, refused "refused")
    | some t =>
      let n := net t
      let cost := Rumor.cost t.market.curve (now - t.market.openedAt) n size
      -- With `player` (and optionally `amount` to put in first): would the game accept this trade? Tried on a
      -- copy of the state with the game's own functions; nothing is kept.
      let accepted : List (String × Json) := match (j.getObjValAs? Nat "player").toOption with
        | none => []
        | some p =>
          let g1 := synced g now k
          let amount := natOr j "amount" 0
          let g2 := if amount = 0 then some g1 else fund g1 p k amount
          [("accepted", toJson ((g2.bind (tradeG · now p k size)).isSome))]
      return (g, Json.mkObj ([("ok", toJson true), ("cost", toJson cost), ("fee", toJson (Rumor.fee cost)),
        ("paid", toJson (cost + Rumor.fee cost)), ("price_before", toJson (priceNow t now)),
        ("price_after", toJson (Rumor.priceAt t.market now (n + size))),
        ("allowed", toJson (decide (Rumor.allowed t.market.curve (n + size)))), ("mark", toJson t.market.mark)]
        ++ accepted))
  | "fund" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (fund (synced g now k) p k (← nat j "amount"))
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' p k)])
  | "defund" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (defund (synced g now k) now p k (← nat j "amount"))
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' p k)])
  | "cash_out" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (cashOut (synced g now k) p k)
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' p k)])
  | "trade" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"; let size ← int j "size"
    let g1 := synced g now k
    let paid := (g1.tables[k]?.map (fun t =>
      Rumor.pay t.market.curve (now - t.market.openedAt) (net t) size)).getD 0
    return step1 (tradeG g1 now p k size)
      (fun g' => [("paid", toJson paid), ("price", toJson (priceOf g' k now)), ("mark", toJson (markOf g' k)),
        ("seat", seatJson g' p k)])
  | "rule_real" =>
    let now ← nat j "now"; let k ← nat j "market"
    return step1 (ruleG (synced g now k) k) (fun g' => [("settled_at", toJson Rumor.top), ("wallets", toJson g'.wallets)])
  | "void_market" =>
    let now ← nat j "now"; let k ← nat j "market"
    let g1 := synced g now k
    return step1 (voidTable g1 k) (fun g' => [("settled_at", toJson (markOf g1 k)), ("wallets", toJson g'.wallets)])
  | "season_reset" =>
    return step1 (seasonReset g) (fun g' => [("wallets", toJson g'.wallets)])
  | "state" =>
    let now ← nat j "now"
    return (g, Json.mkObj [("ok", toJson true), ("wallets", toJson g.wallets), ("minted", toJson g.minted),
      ("burned", toJson g.burned), ("conserved", toJson (conservedNow g)),
      ("markets", Json.arr (tables g now).toArray), ("leaderboard", Json.arr (leaderboard g).toArray)])
  | other => throw s!"unknown cmd: {other}"

partial def loop (stdin stdout : IO.FS.Stream) (g : Game) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let text := line.trimAscii.toString
  if text.isEmpty then loop stdin stdout g
  else
    let (g', reply) :=
      match Json.parse text >>= step g with
      | .ok r => r
      | .error e => (g, refused e)
    stdout.putStrLn reply.compress
    stdout.flush
    loop stdin stdout g'

end SoonPerp

def main : IO Unit := do
  SoonPerp.loop (← IO.getStdin) (← IO.getStdout) Soon.RumorGame.empty
