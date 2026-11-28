module

public import MahjongDomain.HandSnapshot
public import MahjongScore.Settlement.Context

@[expose] public section

namespace MahjongScore

open MahjongDomain

inductive Wind where
  | east
  | south
  | west
  | north
  deriving DecidableEq, Repr, BEq

inductive RiichiState where
  | none
  | riichi
  | doubleRiichi
  deriving DecidableEq, Repr, BEq

inductive Yaku where
  | riichi
  | doubleRiichi
  | ippatsu
  | menzenTsumo
  | haitei
  | houtei
  | rinshan
  | chankan
  | tanyao
  | pinfu
  | iipeikou
  | ryanpeikou
  | yakuhai
  | sanshokuDoujun
  | ittsu
  | chanta
  | junchan
  | honitsu
  | chinitsu
  | toitoi
  | sanankou
  | sankantsu
  | sanshokuDoukou
  | shousangen
  | honroutou
  | chiitoitsu
  | daisangen
  | shousuushii
  | daisuushii
  | suuankou
  | suukantsu
  | tsuuiisou
  | chinroutou
  | ryuuiisou
  | kokushi
  | chuuren
  | tenhou
  | chiihou
  | kazoeYakuman
  deriving DecidableEq, Repr, BEq

structure YakuAward where
  yaku : Yaku
  han : Nat
  yakumanUnits : Nat := 0
  deriving DecidableEq, Repr, BEq

inductive HandLimit where
  | none
  | mangan
  | haneman
  | baiman
  | sanbaiman
  | yakuman (units : Nat)
  deriving DecidableEq, Repr, BEq

structure ScoringRules where
  openTanyao : Bool
  kiriageMangan : Bool
  kazoeYakuman : Bool
  doubleYakuman : Bool
  stackYakuman : Bool
  doubleWindPairFu : Bool
  akaDora : Bool
  deriving DecidableEq, Repr, BEq

/-- A configurable common yonma baseline, not a claim that every venue uses identical rules. -/
def commonYonmaRules : ScoringRules :=
  { openTanyao := true
    kiriageMangan := false
    kazoeYakuman := true
    doubleYakuman := true
    stackYakuman := true
    doubleWindPairFu := true
    akaDora := true }

structure HandEvaluationContext where
  winningTile : Tile37
  prevalentWind : Wind
  seatWind : Wind
  method : WinMethod
  riichi : RiichiState
  ippatsu : Bool
  haitei : Bool
  houtei : Bool
  rinshan : Bool
  chankan : Bool
  tenhou : Bool
  chiihou : Bool
  doraIndicators : List Tile37
  uraDoraIndicators : List Tile37
  deriving DecidableEq, Repr

structure HandEvaluationInput where
  hand : HandSnapshot
  context : HandEvaluationContext
  rules : ScoringRules

inductive HandEvaluationError where
  | invalidTileCounts
  | invalidMeldComposition
  | invalidHandSize
  | winningTileMissing
  | invalidContext
  | noWinningInterpretation
  | noYaku
  deriving DecidableEq, Repr

end MahjongScore
