module

public import MahjongScore.HandValue
public import MahjongScore.Settlement.Context

@[expose] public section

namespace MahjongScore

/-- Round a positive payment upward to the next 100-point multiple. -/
def roundUpToHundred (points : Nat) : Nat :=
  ((points + 99) / 100) * 100

/-- Charge the discarder separately for every accepted ron winner. -/
def ronDelta
    (value : HandValue)
    (context : WinSettlementContext)
    (discarder : PlayerId) : PointDelta :=
  context.winnersByPriority.foldl
    (fun delta winner =>
      let multiplier := if winner == context.dealer then 6 else 4
      let amount := Int.ofNat (roundUpToHundred (value.baseValue * multiplier))
      delta.transfer discarder winner amount)
    PointDelta.zero

/-- Split a tsumo payment among the three opponents. -/
def tsumoDelta
    (value : HandValue)
    (context : WinSettlementContext)
    (winner : PlayerId) : PointDelta :=
  PlayerId.all.foldl
    (fun delta payer =>
      if payer == winner then
        delta
      else
        let multiplier := if winner == context.dealer || payer == context.dealer then 2 else 1
        let amount := Int.ofNat (roundUpToHundred (value.baseValue * multiplier))
        delta.transfer payer winner amount)
    PointDelta.zero

/--
Calculate the hand-value payment movement only. Each accepted ron winner is paid independently;
honba and kyotaku are separate deltas.
-/
def calculateDeltaA
    (value : HandValue)
    (context : WinSettlementContext) : Except SettlementError PointDelta := do
  if value.baseValue == 0 || value.baseValue % 10 != 0 then
    throw .invalidHandValue
  let winner ← context.priorityWinner
  match context.method, context.discarder with
  | .ron, some discarder =>
      return ronDelta value context discarder
  | .ron, none =>
      throw .missingDiscarder
  | .tsumo, none =>
      return tsumoDelta value context winner
  | .tsumo, some _ =>
      throw .unexpectedDiscarder

end MahjongScore
