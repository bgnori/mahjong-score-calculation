module

public import MahjongScore.HandEvaluation.Types

@[expose] public section

namespace MahjongScore

/-- Resolved scoring details used to calculate the hand-value payment movement. -/
structure HandValue where
  /-- Payment base after caps; a regular hand starts from `fu × 2^(han+2)`. -/
  baseValue : Nat
  /-- Qualifying total han; actual yakuman hands use zero while counted yakuman retain theirs. -/
  han : Nat := 0
  fu : Nat := 0
  /-- Yaku awards exclude dora, whose total is recorded separately. -/
  yaku : List YakuAward := []
  doraCount : Nat := 0
  yakumanUnits : Nat := 0
  limit : HandLimit := .none
  deriving DecidableEq, Repr, BEq

end MahjongScore
