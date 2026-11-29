module

public import MahjongScore.HandEvaluation.Yaku

@[expose] public section

namespace MahjongScore

open MahjongDomain

def roundUpFu (fu : Nat) : Nat :=
  ((fu + 9) / 10) * 10

def pairFu (pair : Tile) (context : HandEvaluationContext) (rules : ScoringRules) : Nat :=
  let isDragonPair := Tile.isDragon pair
  let isRoundWindPair := pair == context.prevalentWind.tile
  let isSeatWindPair := pair == context.seatWind.tile
  let windFu :=
    if isRoundWindPair && isSeatWindPair then
      if rules.doubleWindPairFu then 4 else 2
    else
      (if isRoundWindPair then 2 else 0) +
        (if isSeatWindPair then 2 else 0)
  (if isDragonPair then 2 else 0) + windFu

def meldFu : ScoringMeld → Nat
  | .sequence _ _ _ _ => 0
  | .triplet tile isOpen isKan =>
      let base := if isOpen then 2 else 4
      let terminalMultiplier := if Tile.isTerminalOrHonor tile then 2 else 1
      let kanMultiplier := if isKan then 4 else 1
      base * terminalMultiplier * kanMultiplier

def waitFu : WinningPlacement → Nat
  | .pair => 2
  | .sequence _ .ryanmen => 0
  | .sequence _ .kanchan => 2
  | .sequence _ .penchan => 2
  | .triplet _ => 0

def isPinfuTsumo
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement)
    (melds : List ScoringMeld) : Bool :=
  input.context.method == .tsumo &&
    (regularShapeYaku input shape placement melds).any
      (fun award => award.yaku == .pinfu)

def calculateFu
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement) : Nat :=
  match shape with
  | .sevenPairs => 25
  | .thirteenOrphans _ => 0
  | .standard decomposition =>
      let melds := effectiveMelds input.hand input.context.method shape placement
      if isPinfuTsumo input shape placement melds then
        20
      else
        let closedRonFu :=
          if handIsClosed input.hand && input.context.method == .ron then 10 else 0
        let tsumoFu := if input.context.method == .tsumo then 2 else 0
        let rawFu := 20 + closedRonFu + tsumoFu +
          pairFu decomposition.pair.tile input.context input.rules +
          (melds.map meldFu).foldl (· + ·) 0 +
          waitFu placement
        let minimumFu :=
          if input.context.method == .ron && !handIsClosed input.hand && rawFu == 20
          then 30 else rawFu
        roundUpFu minimumFu

end MahjongScore
