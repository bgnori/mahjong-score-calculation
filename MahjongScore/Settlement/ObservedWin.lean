module

import MahjongScore.HandEvaluation.Evaluator
public import MahjongScore.Settlement.DeltaA
public import MahjongScore.Settlement.DeltaB
public import MahjongScore.Settlement.DeltaC

namespace MahjongScore

open MahjongDomain

public structure ObservedWinSettlement where
  baseValue : Nat
  deltaA : PointDelta
  deltaB : PointDelta
  deltaC : PointDelta

/-- Settle one accepted win. The caller resolves multi-ron priority before supplying honba and kyotaku. -/
public def settleObservedWin (han fu yakumanUnits : Nat) (method : WinMethod)
    (winner dealer : PlayerId) (discarder : Option PlayerId) (honba kyotakuPointBalance : Nat) :
    Except SettlementError ObservedWinSettlement := do
  let (limit, baseValue) := resolveHandLimit han fu yakumanUnits commonYonmaRules
  let value : HandValue := { baseValue, han, fu, yakumanUnits, limit }
  let context : WinSettlementContext :=
    { method, winnersByPriority := [winner], discarder, dealer }
  let deltaA ← calculateDeltaA value context
  let deltaB ← calculateDeltaB tenhouJantamaYonmaKyotakuRow (Int.ofNat kyotakuPointBalance) context
  let deltaC ← calculateDeltaC tenhouJantamaYonmaHonbaRow honba context
  return { baseValue, deltaA, deltaB, deltaC }

end MahjongScore
