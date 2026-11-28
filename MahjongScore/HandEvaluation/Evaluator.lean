module

public import MahjongScore.HandEvaluation.Fu
public import MahjongScore.HandValue

@[expose] public section

namespace MahjongScore

open MahjongDomain

structure HandEvaluationResult where
  shape : HandShape
  placement : WinningPlacement
  value : HandValue
  deriving DecidableEq, Repr

def sumYakuHan (awards : List YakuAward) : Nat :=
  awards.foldl (fun total award => total + award.han) 0

def sumYakumanUnits (awards : List YakuAward) : Nat :=
  awards.foldl (fun total award => total + award.yakumanUnits) 0

def resolveHandLimit
    (han fu yakumanUnits : Nat)
    (rules : ScoringRules) : HandLimit × Nat :=
  if yakumanUnits > 0 then
    (.yakuman yakumanUnits, 8000 * yakumanUnits)
  else if han >= 13 && rules.kazoeYakuman then
    (.yakuman 1, 8000)
  else if han >= 11 then
    (.sanbaiman, 6000)
  else if han >= 8 then
    (.baiman, 4000)
  else if han >= 6 then
    (.haneman, 3000)
  else
    let rawBaseValue := fu * 2 ^ (han + 2)
    if rawBaseValue >= 2000 ||
        (rules.kiriageMangan && rawBaseValue >= 1920) then
      (.mangan, 2000)
    else
      (.none, rawBaseValue)

def evaluateInterpretation
    (input : HandEvaluationInput)
    (doraCount : Nat)
    (shape : HandShape)
    (placement : WinningPlacement) : Option HandEvaluationResult :=
  let awards := selectedYakuAwards input shape placement
  let yakumanUnits := sumYakumanUnits awards
  let yakuHan := sumYakuHan awards
  if yakumanUnits == 0 && yakuHan == 0 then
    none
  else
    let han := if yakumanUnits > 0 then 0 else yakuHan + doraCount
    let fu := calculateFu input shape placement
    let (limit, baseValue) := resolveHandLimit han fu yakumanUnits input.rules
    let resolvedYakumanUnits :=
      match limit with
      | .yakuman units => units
      | _ => 0
    let resolvedAwards :=
      if yakumanUnits == 0 && resolvedYakumanUnits > 0 then
        awards ++ [yakumanAward .kazoeYakuman resolvedYakumanUnits]
      else
        awards
    some
      { shape
        placement
        value :=
          { baseValue
            han
            fu
            yaku := resolvedAwards
            doraCount
            yakumanUnits := resolvedYakumanUnits
            limit } }

def preferHigherValue
    (candidate current : HandEvaluationResult) : HandEvaluationResult :=
  if candidate.value.baseValue > current.value.baseValue then candidate else current

def evaluateHand
    (input : HandEvaluationInput) : Except HandEvaluationError HandEvaluationResult := do
  validateHandEvaluationInput input
  let doraCount := countAllDora input.hand input.context input.rules
  let candidates :=
    (enumerateHandShapes input).flatMap fun shape =>
      (winningPlacements shape input.context.winningTile.normalized).filterMap fun placement =>
        evaluateInterpretation input doraCount shape placement
  match candidates with
  | [] => throw .noYaku
  | first :: rest => return rest.foldl preferHigherValue first

end MahjongScore
