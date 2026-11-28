module

public import MahjongScore.PointVector

@[expose] public section

namespace MahjongScore

inductive WinMethod where
  | ron
  | tsumo
  deriving DecidableEq, Repr, BEq

/--
For ron, `winnersByPriority` is ordered from the winner nearest the discarder to the farthest.
It contains only winners accepted by the selected ruleset; multi-ron eligibility is resolved
upstream. For tsumo, it contains the sole winner. `discarder` is set only for ron.
-/
structure WinSettlementContext where
  method : WinMethod
  winnersByPriority : List PlayerId
  discarder : Option PlayerId
  dealer : PlayerId
  deriving DecidableEq, Repr

inductive SettlementError where
  | noWinners
  | duplicateWinners
  | missingDiscarder
  | discarderIsWinner
  | unexpectedDiscarder
  | multipleTsumoWinners
  | invalidHandValue
  | invalidKyotakuTableRow
  | invalidKyotakuBalance
  deriving DecidableEq, Repr

namespace WinSettlementContext

def validate (context : WinSettlementContext) : Except SettlementError Unit := do
  if context.winnersByPriority.isEmpty then
    throw .noWinners
  if context.winnersByPriority.Nodup then
    pure ()
  else
    throw .duplicateWinners
  match context.method, context.discarder with
  | .ron, none => throw .missingDiscarder
  | .ron, some discarder =>
      if context.winnersByPriority.contains discarder then
        throw .discarderIsWinner
  | .tsumo, some _ => throw .unexpectedDiscarder
  | .tsumo, none =>
      if context.winnersByPriority.length != 1 then
        throw .multipleTsumoWinners

def priorityWinner (context : WinSettlementContext) : Except SettlementError PlayerId := do
  context.validate
  match context.winnersByPriority with
  | winner :: _ => pure winner
  | [] => throw .noWinners

end WinSettlementContext

end MahjongScore
