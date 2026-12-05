import Lean
import MahjongScore

open Lean
open MahjongScore
open MahjongDomain

/--
JSON settlement interface for one accepted win. Consumers (such as the game
recording loader) send observed scoring inputs and receive the three point
deltas of `afterBalance = beforeBalance + Δa + Δb + Δc`. Multi-ron priority is
resolved upstream: a non-priority winner is sent with zero honba and zero
kyotaku balance.
-/

def playerOfSeat : Nat → Except String PlayerId
  | 0 => .ok .player1
  | 1 => .ok .player2
  | 2 => .ok .player3
  | 3 => .ok .player4
  | _ => .error "seat is outside 0..3"

def deltaToJson (delta : PointDelta) : Json :=
  Json.arr #[
    toJson delta.player1,
    toJson delta.player2,
    toJson delta.player3,
    toJson delta.player4,
    toJson delta.kyotaku
  ]

def settlementErrorMessage (error : SettlementError) : String :=
  s!"settlement error: {repr error}"

def settleRequest (request : Json) : Except String Json := do
  let fu ← request.getObjVal? "fu" >>= Json.getNat?
  let han ← request.getObjVal? "han" >>= Json.getNat?
  let yakumanUnits ← request.getObjVal? "yakuman_units" >>= Json.getNat?
  let methodName ← request.getObjVal? "method" >>= Json.getStr?
  let method ← match methodName with
    | "ron" => pure WinMethod.ron
    | "tsumo" => pure WinMethod.tsumo
    | _ => throw "unsupported win method"
  let winner ← playerOfSeat (← request.getObjVal? "winner_seat" >>= Json.getNat?)
  let dealer ← playerOfSeat (← request.getObjVal? "dealer_seat" >>= Json.getNat?)
  let honba ← request.getObjVal? "honba" >>= Json.getNat?
  let kyotakuPointBalance ← request.getObjVal? "kyotaku_point_balance" >>= Json.getNat?
  let discarderValue ← request.getObjVal? "discarder_seat"
  let discarder ←
    if discarderValue.isNull then
      pure none
    else do
      pure (some (← playerOfSeat (← discarderValue.getNat?)))
  let (limit, baseValue) := resolveHandLimit han fu yakumanUnits commonYonmaRules
  let value : HandValue := { baseValue, han, fu, yakumanUnits, limit }
  let context : WinSettlementContext :=
    { method, winnersByPriority := [winner], discarder, dealer }
  let deltaA ← (calculateDeltaA value context).mapError settlementErrorMessage
  let deltaB ←
    (calculateDeltaB tenhouJantamaYonmaKyotakuRow (Int.ofNat kyotakuPointBalance) context).mapError
      settlementErrorMessage
  let deltaC ←
    (calculateDeltaC tenhouJantamaYonmaHonbaRow honba context).mapError settlementErrorMessage
  return Json.mkObj [
    ("base_value", toJson baseValue),
    ("delta_a", deltaToJson deltaA),
    ("delta_b", deltaToJson deltaB),
    ("delta_c", deltaToJson deltaC)
  ]

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input with
  | .error error =>
    IO.eprintln s!"invalid JSON input: {error}"
    return 1
  | .ok json =>
    match json.getObjVal? "requests" >>= Json.getArr? with
    | .error error =>
      IO.eprintln s!"invalid request shape: {error}"
      return 1
    | .ok requests =>
      let mut results : Array Json := #[]
      for request in requests do
        match settleRequest request with
        | .error error =>
          IO.eprintln error
          return 1
        | .ok result =>
          results := results.push result
      IO.println (Json.mkObj [("results", Json.arr results)]).compress
      return 0
