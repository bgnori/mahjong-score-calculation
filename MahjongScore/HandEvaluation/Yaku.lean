module

public import MahjongScore.HandEvaluation.Patterns

@[expose] public section

namespace MahjongScore

open MahjongDomain

def regularAward (yaku : Yaku) (han : Nat) : YakuAward :=
  { yaku, han, yakumanUnits := 0 }

def yakumanAward (yaku : Yaku) (units : Nat) : YakuAward :=
  { yaku, han := 0, yakumanUnits := units }

def awardIf (condition : Bool) (yaku : Yaku) (han : Nat) : List YakuAward :=
  if condition then [regularAward yaku han] else []

def suitedRanks : List Rank := List.ofFn fun rank : Rank => rank
def sequenceStarts : List (Suit × Fin 7) :=
  Suit.all.flatMap fun suit => List.ofFn fun start : Fin 7 => (suit, start)

def hasSuit (counts : TileCounts) (suit : Suit) : Bool :=
  suitedRanks.any fun rank => counts (.suited suit rank) > 0

def presentSuitCount (counts : TileCounts) : Nat :=
  (Suit.all.filter (hasSuit counts)).length

def hasHonors (counts : TileCounts) : Bool :=
  Tile.all.any fun tile => Tile.isHonor tile && counts tile > 0

def allTilesSatisfy (counts : TileCounts) (predicate : Tile → Bool) : Bool :=
  Tile.all.all fun tile => counts tile == 0 || predicate tile

def sequenceMultiplicity (melds : List ScoringMeld) (suit : Suit) (start : Fin 7) : Nat :=
  (melds.filter fun meld =>
    match meld with
    | .sequence meldSuit meldStart _ _ => meldSuit == suit && meldStart == start
    | .triplet _ _ _ => false).length

def sequenceCount (melds : List ScoringMeld) : Nat :=
  (melds.filter ScoringMeld.isSequence).length

def tripletTiles (melds : List ScoringMeld) : List Tile :=
  melds.filterMap ScoringMeld.tile?

def hasTriplet (melds : List ScoringMeld) (tile : Tile) : Bool :=
  (tripletTiles melds).any (· == tile)

def dragonTiles : List Tile :=
  [.honor Honor.white, .honor Honor.green, .honor Honor.red]

def windTiles : List Tile :=
  [.honor Honor.east, .honor Honor.south, .honor Honor.west, .honor Honor.north]

def tripletCountOf (melds : List ScoringMeld) (tiles : List Tile) : Nat :=
  tiles.filter (hasTriplet melds) |>.length

def concealedTripletCount (melds : List ScoringMeld) : Nat :=
  (melds.filter fun meld =>
    match meld with
    | .triplet _ isOpen _ => !isOpen
    | .sequence _ _ _ _ => false).length

def hasSanshokuDoujun (melds : List ScoringMeld) : Bool :=
  (List.ofFn fun start : Fin 7 => start).any fun start =>
    Suit.all.all fun suit => sequenceMultiplicity melds suit start > 0

def hasIttsu (melds : List ScoringMeld) : Bool :=
  Suit.all.any fun suit =>
    sequenceStarts.any fun (candidateSuit, start) =>
      candidateSuit == suit && start.val == 0 &&
        sequenceMultiplicity melds suit start > 0 &&
        sequenceMultiplicity melds suit ⟨3, by decide⟩ > 0 &&
        sequenceMultiplicity melds suit ⟨6, by decide⟩ > 0

def hasSanshokuDoukou (melds : List ScoringMeld) : Bool :=
  suitedRanks.any fun rank =>
    Suit.all.all fun suit => hasTriplet melds (.suited suit rank)

def hasRyanpeikou (melds : List ScoringMeld) : Bool :=
  sequenceCount melds == 4 &&
    (sequenceStarts.filter fun (suit, start) =>
      sequenceMultiplicity melds suit start == 2).length == 2

def hasIipeikou (melds : List ScoringMeld) : Bool :=
  sequenceStarts.any fun (suit, start) =>
    sequenceMultiplicity melds suit start ≥ 2

def meldHasTerminalOrHonor : ScoringMeld → Bool
  | .sequence _ start _ _ => start.val == 0 || start.val == 6
  | .triplet tile _ _ => Tile.isTerminalOrHonor tile

def meldHasTerminal : ScoringMeld → Bool
  | .sequence _ start _ _ => start.val == 0 || start.val == 6
  | .triplet tile _ _ => Tile.isTerminal tile

def isValuePair (pair : Tile) (context : HandEvaluationContext) : Bool :=
  Tile.isDragon pair || pair == context.prevalentWind.tile ||
    pair == context.seatWind.tile

def isPinfu
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement)
    (melds : List ScoringMeld) : Bool :=
  match shape, placement with
  | .standard decomposition, .sequence _ .ryanmen =>
      handIsClosed input.hand &&
        melds.all ScoringMeld.isSequence &&
        !isValuePair decomposition.pair.tile input.context
  | _, _ => false

def contextYakuAwards (context : HandEvaluationContext) (closed : Bool) :
    List YakuAward :=
  awardIf (context.riichi == .riichi) .riichi 1 ++
  awardIf (context.riichi == .doubleRiichi) .doubleRiichi 2 ++
  awardIf context.ippatsu .ippatsu 1 ++
  awardIf (closed && context.method == .tsumo) .menzenTsumo 1 ++
  awardIf context.haitei .haitei 1 ++
  awardIf context.houtei .houtei 1 ++
  awardIf context.rinshan .rinshan 1 ++
  awardIf context.chankan .chankan 1

def yakuhaiAwards
    (input : HandEvaluationInput)
    (melds : List ScoringMeld) : List YakuAward :=
  (tripletTiles melds).foldl
    (fun awards tile =>
      awards ++
        awardIf (tile == input.context.prevalentWind.tile) .yakuhai 1 ++
        awardIf (tile == input.context.seatWind.tile) .yakuhai 1 ++
        awardIf (Tile.isDragon tile) .yakuhai 1)
    []

def regularShapeYaku
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement)
    (melds : List ScoringMeld) : List YakuAward :=
  let counts := input.hand.normalizedOccupiedCounts
  let closed := handIsClosed input.hand
  let pair := shapePair? shape
  let isSevenPairs := match shape with | .sevenPairs => true | _ => false
  let hasHonor := hasHonors counts
  let allSimple := allTilesSatisfy counts (fun tile => !Tile.isTerminalOrHonor tile)
  let allTerminalOrHonor := allTilesSatisfy counts Tile.isTerminalOrHonor
  let hasSequence := sequenceCount melds > 0
  let allTriplets := melds.length == 4 && melds.all ScoringMeld.isTriplet
  let chanta :=
    match pair with
    | some tile =>
        !isSevenPairs && hasHonor && hasSequence && Tile.isTerminalOrHonor tile &&
          melds.all meldHasTerminalOrHonor
    | none => false
  let junchan :=
    match pair with
    | some tile =>
        !isSevenPairs && !hasHonor && hasSequence && Tile.isTerminal tile &&
          melds.all meldHasTerminal
    | none => false
  let suitCount := presentSuitCount counts
  let hasTanyao := allSimple && (closed || input.rules.openTanyao)
  let hasHonitsu := suitCount == 1 && hasHonor
  let hasChinitsu := suitCount == 1 && !hasHonor
  let dragonTriplets := tripletCountOf melds dragonTiles
  let repeatedSequences := hasRyanpeikou melds
  contextYakuAwards input.context closed ++
  (if pair.isSome then yakuhaiAwards input melds else []) ++
  awardIf hasTanyao .tanyao 1 ++
  awardIf (isPinfu input shape placement melds) .pinfu 1 ++
  awardIf (closed && repeatedSequences) .ryanpeikou 3 ++
  awardIf (closed && !repeatedSequences && hasIipeikou melds) .iipeikou 1 ++
  awardIf (hasSanshokuDoujun melds) .sanshokuDoujun (if closed then 2 else 1) ++
  awardIf (hasIttsu melds) .ittsu (if closed then 2 else 1) ++
  awardIf chanta .chanta (if closed then 2 else 1) ++
  awardIf junchan .junchan (if closed then 3 else 2) ++
  awardIf hasHonitsu .honitsu (if closed then 3 else 2) ++
  awardIf hasChinitsu .chinitsu (if closed then 6 else 5) ++
  awardIf allTriplets .toitoi 2 ++
  awardIf (concealedTripletCount melds >= 3) .sanankou 2 ++
  awardIf ((melds.filter ScoringMeld.isKan).length >= 3) .sankantsu 2 ++
  awardIf (hasSanshokuDoukou melds) .sanshokuDoukou 2 ++
  awardIf (dragonTriplets == 2 && pair.any Tile.isDragon) .shousangen 2 ++
  awardIf (allTerminalOrHonor && (allTriplets || isSevenPairs)) .honroutou 2 ++
  awardIf isSevenPairs .chiitoitsu 2

def isKokushiThirteenSided (input : HandEvaluationInput) : Bool :=
  let counts := removeCopies input.hand.normalizedStanding
    input.context.winningTile.normalized 1
  Tile.all.all fun tile =>
    if Tile.isTerminalOrHonor tile then counts tile == 1 else counts tile == 0

def chuurenSuit? (input : HandEvaluationInput) : Option Suit :=
  if !input.hand.fixedMelds.isEmpty then
    none
  else
    let counts := input.hand.normalizedOccupiedCounts
    match Suit.all.filter (hasSuit counts) with
    | [suit] =>
        if hasHonors counts then none
        else
          let meetsBase :=
            suitedRanks.all fun rank =>
              counts (.suited suit rank) ≥
                if rank.val == 0 || rank.val == 8 then 3 else 1
          if meetsBase then some suit else none
    | _ => none

def isPureChuuren (input : HandEvaluationInput) (suit : Suit) : Bool :=
  let counts := removeCopies input.hand.normalizedOccupiedCounts
    input.context.winningTile.normalized 1
  suitedRanks.all fun rank =>
    counts (.suited suit rank) ==
      if rank.val == 0 || rank.val == 8 then 3 else 1

def yakumanShapeAwards
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement)
    (melds : List ScoringMeld) : List YakuAward :=
  let counts := input.hand.normalizedOccupiedCounts
  let pair := shapePair? shape
  let windTriplets := tripletCountOf melds windTiles
  let dragonTriplets := tripletCountOf melds dragonTiles
  let concealedTriplets := concealedTripletCount melds
  let allHonors := allTilesSatisfy counts Tile.isHonor
  let allTerminals := allTilesSatisfy counts Tile.isTerminal
  let allGreen := allTilesSatisfy counts isGreen
  let kokushi := match shape with | .thirteenOrphans _ => true | _ => false
  let chuuren := chuurenSuit? input
  let suuankouUnits :=
    if concealedTriplets == 4 && melds.length == 4 then
      if placement == .pair && input.rules.doubleYakuman then 2 else 1
    else 0
  let kokushiUnits :=
    if kokushi then
      if isKokushiThirteenSided input && input.rules.doubleYakuman then 2 else 1
    else 0
  let daisuushiiUnits :=
    if windTriplets == 4 then
      if input.rules.doubleYakuman then 2 else 1
    else 0
  let chuurenUnits :=
    match chuuren with
    | some suit =>
        if isPureChuuren input suit && input.rules.doubleYakuman then 2 else 1
    | none => 0
  let awards :=
    awardIf (dragonTriplets == 3) .daisangen 0 ++
    awardIf (windTriplets == 3 && pair.any Tile.isWind) .shousuushii 0 ++
    (if daisuushiiUnits > 0 then [yakumanAward .daisuushii daisuushiiUnits] else []) ++
    (if suuankouUnits > 0 then [yakumanAward .suuankou suuankouUnits] else []) ++
    awardIf ((melds.filter ScoringMeld.isKan).length == 4) .suukantsu 0 ++
    awardIf allHonors .tsuuiisou 0 ++
    awardIf allTerminals .chinroutou 0 ++
    awardIf allGreen .ryuuiisou 0 ++
    (if kokushiUnits > 0 then [yakumanAward .kokushi kokushiUnits] else []) ++
    (if chuurenUnits > 0 then [yakumanAward .chuuren chuurenUnits] else []) ++
    awardIf input.context.tenhou .tenhou 0 ++
    awardIf input.context.chiihou .chiihou 0
  awards.map fun award =>
    if award.yakumanUnits > 0 then
      { award with
        yakumanUnits := if input.rules.doubleYakuman then award.yakumanUnits else 1 }
    else
      { award with yakumanUnits := 1 }

def selectedYakuAwards
    (input : HandEvaluationInput)
    (shape : HandShape)
    (placement : WinningPlacement) : List YakuAward :=
  let melds := effectiveMelds input.hand input.context.method shape placement
  let yakuman := yakumanShapeAwards input shape placement melds
  if yakuman.isEmpty then
    regularShapeYaku input shape placement melds
  else if input.rules.stackYakuman then
    yakuman
  else
    match yakuman with
    | first :: _ => [first]
    | [] => []

end MahjongScore
