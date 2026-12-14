import Lean.Data.Json
import Soon

/-!
# soon-engine: the game as a command-line process

Reads one JSON command per line on standard input and writes one JSON reply per line on standard output. It
holds a `Soon.Game.Game` and changes it only by calling the functions in `Soon/`; there is no accounting in
this file. A refused command replies `{"ok":false,...}` and leaves the state as it was.

The process has no clock and no storage. Every command that depends on time carries `now` (seconds), so the
same commands always give the same state: to restore a game, replay its accepted commands.

What is proven is the functions this file calls. This file itself (parsing, printing, the sweep loop) is
tested by `tests/engine/`, not proven. Every reply to a state-changing command reports `conserved`, computed
from the state, not assumed.
-/

open Lean Soon Soon.Lite Soon.Game

namespace SoonEngine

def nat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def int (j : Json) (k : String) : Except String Int := j.getObjValAs? Int k

def counters (j : Json) : Except String Counters := do
  return ⟨← nat j "replies", ← nat j "reposts", ← nat j "quotes"⟩

/-- `Conserved`, computed. -/
def conservedNow (g : Game) : Bool := g.wallets.sum + vaults g.tables + g.burned == g.minted

/-- How far a table's engine is from its balance sheet at heat `o`, in millionths of a play USDC. Zero right
after any operation at that heat; between operations a heat move can leave rounding dust. -/
def drift (e : Engine) (o : Nat) : Int :=
  (e.vault : Int) + e.lossAccum - (sumOf (equityAt o) e.accounts + e.insurance)

def accountJson (a : Account) (o : Nat) : Json :=
  Json.mkObj [("capital", toJson a.capital), ("pnl", toJson a.pnl), ("pos", toJson a.pos),
    ("entry", toJson a.entry), ("equity", toJson (equityAt o a))]

def tableJson (k : Nat) (t : Table) (now : Nat) : Json :=
  let o := heatAt t.market now
  let seats := (t.seats.zip (t.engine.accounts.drop 1)).map (fun (p, a) =>
    (accountJson a o).setObjVal! "player" (toJson p))
  Json.mkObj [("market", toJson k), ("opened_at", toJson t.market.openedAt),
    ("closes_at", toJson (closesAt t.market)), ("open", toJson (isOpen t.market now && !t.settled)),
    ("settled", toJson t.settled), ("heat", toJson o), ("readings", toJson t.market.snaps.length),
    ("margin_bps", toJson (marginBps t.market now)), ("vault", toJson t.engine.vault),
    ("loss_accum", toJson t.engine.lossAccum), ("drift", toJson (drift t.engine o)),
    ("house", (t.engine.accounts[0]?.map (accountJson · o)).getD Json.null), ("seats", Json.arr seats.toArray)]

def tables (g : Game) (now : Nat) : List Json :=
  (List.range g.tables.length).filterMap (fun k => g.tables[k]?.map (tableJson k · now))

def leaderboard (g : Game) (now : Nat) : List Json :=
  let rows := (List.range g.wallets.length).map (fun p => (p, worth g now p))
  let sorted := rows.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  sorted.toList.map (fun (p, w) => Json.mkObj [("player", toJson p), ("worth", toJson w)])

def ok (g : Game) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("ok", toJson true)] ++ extra ++ [("conserved", toJson (conservedNow g))])

def refused (why : String) : Json := Json.mkObj [("ok", toJson false), ("error", toJson why)]

def seatJson (g : Game) (now p k : Nat) : Json :=
  match g.tables[k]? with
  | none => Json.null
  | some t =>
    match seatOf t p with
    | none => Json.null
    | some i => (t.engine.accounts[i]?.map (accountJson · (heatAt t.market now))).getD Json.null

/-- Liquidate every seat of table `k` that is under maintenance margin. Returns the players liquidated. -/
def sweep (g : Game) (now k : Nat) : Game × List Nat :=
  match g.tables[k]? with
  | none => (g, [])
  | some t =>
    (List.range t.seats.length).foldl (fun (g, done) j =>
      match liquidateG g now k (j + 1) with
      | some g' => (g', done ++ [t.seats[j]?.getD 0])
      | none => (g, done)) (g, [])

/-- Apply one command. Returns the new state and the reply. -/
def step (g : Game) (j : Json) : Except String (Game × Json) := do
  let cmd ← j.getObjValAs? String "cmd"
  let step1 (r : Option Game) (extra : Game → List (String × Json)) : Game × Json :=
    match r with
    | some g' => (g', ok g' (extra g'))
    | none => (g, refused "refused")
  match cmd with
  | "add_player" =>
    let g' := addPlayer g
    return (g', ok g' [("player", toJson g.wallets.length)])
  | "open_market" =>
    let now ← nat j "now"
    let age := (j.getObjValAs? Nat "age").toOption.getD 0
    return step1 (openTable g now age (← counters j) (← nat j "spotter"))
      (fun g' => [("market", toJson g.tables.length), ("heat", toJson ((g'.tables[g.tables.length]?.map
        (heatAt ·.market now)).getD 0))])
  | "record" =>
    let now ← nat j "now"; let k ← nat j "market"
    return step1 (recordG g now k (← counters j))
      (fun g' => [("heat", toJson ((g'.tables[k]?.map (heatAt ·.market now)).getD 0))])
  | "fund" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (fund g now p k (← nat j "amount"))
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' now p k)])
  | "defund" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (defund g now p k (← nat j "amount"))
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' now p k)])
  | "cash_out" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"
    return step1 (cashOut g now p k)
      (fun g' => [("wallet", toJson (g'.wallets[p]?.getD 0)), ("seat", seatJson g' now p k)])
  | "trade" =>
    let now ← nat j "now"; let p ← nat j "player"; let k ← nat j "market"; let size ← int j "size"
    let price := (g.tables[k]?.map (fun t => quote (heatAt t.market now) (playersNet t.engine 0) size)).getD 0
    return step1 (tradeG g now p k size)
      (fun g' => [("price", toJson price), ("seat", seatJson g' now p k)])
  | "liquidate" =>
    let now ← nat j "now"; let k ← nat j "market"
    let (g', done) := sweep g now k
    return (g', ok g' [("liquidated", toJson done)])
  | "close_market" =>
    let now ← nat j "now"; let k ← nat j "market"
    let final := (g.tables[k]?.map (finalHeat ·.market)).getD 0
    return step1 (closeTable g now k) (fun g' => [("final_heat", toJson final), ("wallets", toJson g'.wallets)])
  | "void_market" =>
    let now ← nat j "now"; let k ← nat j "market"
    let heat := (g.tables[k]?.map (heatAt ·.market now)).getD 0
    return step1 (voidTable g now k) (fun g' => [("settled_at", toJson heat), ("wallets", toJson g'.wallets)])
  | "season_reset" =>
    return step1 (seasonReset g) (fun g' => [("wallets", toJson g'.wallets)])
  | "state" =>
    let now ← nat j "now"
    return (g, Json.mkObj [("ok", toJson true), ("wallets", toJson g.wallets), ("minted", toJson g.minted),
      ("burned", toJson g.burned), ("conserved", toJson (conservedNow g)),
      ("markets", Json.arr (tables g now).toArray), ("leaderboard", Json.arr (leaderboard g now).toArray)])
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

end SoonEngine

def main : IO Unit := do
  SoonEngine.loop (← IO.getStdin) (← IO.getStdout) Soon.Game.empty
