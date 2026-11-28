module

public import MahjongScore.HandEvaluation.Types
public import MahjongDomain.Orphans

@[expose] public section

namespace MahjongScore

open MahjongDomain

inductive ScoringMeld where
  | sequence (suit : Suit) (start : Fin 7) (isOpen : Bool) (isKan : Bool)
  | triplet (tile : Tile) (isOpen : Bool) (isKan : Bool)
  deriving DecidableEq, Repr, BEq

inductive HandShape where
  | standard (decomposition : MentsuHandDecomposition)
  | sevenPairs
  | thirteenOrphans (pair : Tile)
  deriving DecidableEq, Repr

def ScoringMeld.ofCandidate : MentsuCandidate → ScoringMeld
  | .shuntsu seq => .sequence seq.suit seq.start false false
  | .koutsu tile => .triplet tile false false

def ScoringMeld.ofFixedMeld : FixedMeldShape → ScoringMeld
  | .chi seq _ => .sequence seq.suit seq.start true false
  | .pon tile _ => .triplet tile true false
  | .daiminkan tile _ => .triplet tile true true
  | .kakan tile _ => .triplet tile true true
  | .ankan tile => .triplet tile false true

def ScoringMeld.isSequence : ScoringMeld → Bool
  | .sequence _ _ _ _ => true
  | .triplet _ _ _ => false

def ScoringMeld.isTriplet : ScoringMeld → Bool
  | .sequence _ _ _ _ => false
  | .triplet _ _ _ => true

def ScoringMeld.isOpen : ScoringMeld → Bool
  | .sequence _ _ isOpen _ => isOpen
  | .triplet _ isOpen _ => isOpen

def ScoringMeld.isKan : ScoringMeld → Bool
  | .sequence _ _ _ _ => false
  | .triplet _ _ isKan => isKan

def ScoringMeld.containsTile (meld : ScoringMeld) (tile : Tile) : Bool :=
  match meld with
  | .sequence suit start _ _ =>
      tile == .suited suit ⟨start.val, by omega⟩ ||
        tile == .suited suit ⟨start.val + 1, by omega⟩ ||
        tile == .suited suit ⟨start.val + 2, by omega⟩
  | .triplet meldTile _ _ => tile == meldTile

def ScoringMeld.startRank? : ScoringMeld → Option Nat
  | .sequence _ start _ _ => some start.val
  | .triplet _ _ _ => none

def ScoringMeld.tile? : ScoringMeld → Option Tile
  | .sequence _ _ _ _ => none
  | .triplet tile _ _ => some tile

def fixedScoringMelds (hand : HandSnapshot) : List ScoringMeld :=
  hand.fixedMelds.map (fun meld => ScoringMeld.ofFixedMeld meld.shape)

def handIsClosed (hand : HandSnapshot) : Bool :=
  (fixedScoringMelds hand).all (fun meld => !meld.isOpen)

def removeCopies (counts : TileCounts) (tile : Tile) (amount : Nat) : TileCounts :=
  fun current => counts current - if current = tile then amount else 0

def removeOne (counts : TileCounts) (tile : Tile) : TileCounts :=
  removeCopies counts tile 1

def removeMeld (counts : TileCounts) (meld : MentsuCandidate) : TileCounts :=
  meld.orderedTiles.foldl removeOne counts

def firstPresentTile (counts : TileCounts) : Option Tile :=
  Tile.all.find? (fun tile => decide (counts tile > 0))

def sequenceFromFirstTile (tile : Tile) : Option MentsuCandidate :=
  match tile with
  | .suited suit rank =>
      if h : rank.val ≤ 6 then
        some (.shuntsu ⟨suit, ⟨rank.val, by omega⟩⟩)
      else
        none
  | .honor _ => none

def decomposeMeldsFuel : Nat → Nat → TileCounts → List (List MentsuCandidate)
  | 0, _, _ => []
  | Nat.succ _fuel, 0, counts =>
      if counts.total == 0 then [[]] else []
  | Nat.succ fuel, Nat.succ needed, counts =>
      match firstPresentTile counts with
      | none => []
      | some tile =>
          let triplets :=
            if 3 ≤ counts tile then
              (decomposeMeldsFuel fuel needed (removeCopies counts tile 3)).map
                (MentsuCandidate.koutsu tile :: ·)
            else
              []
          let sequences :=
            match sequenceFromFirstTile tile with
            | none => []
            | some candidate =>
                if candidate.orderedTiles.all (fun part => 0 < counts part) then
                  (decomposeMeldsFuel fuel needed (removeMeld counts candidate)).map
                    (candidate :: ·)
                else
                  []
          triplets ++ sequences

def decomposeMelds (counts : TileCounts) (needed : Nat) : List (List MentsuCandidate) :=
  decomposeMeldsFuel (counts.total + 1) needed counts

def standardShapes (input : HandEvaluationInput) : List HandShape :=
  let fixedCount := input.hand.fixedMelds.length
  if fixedCount > 4 then
    []
  else
    let counts := input.hand.normalizedStanding
    let needed := 4 - fixedCount
    Tile.all.flatMap fun tile =>
      if 2 ≤ counts tile then
        let remaining := removeCopies counts tile 2
        (decomposeMelds remaining needed).map fun candidates =>
          .standard ⟨⟨tile⟩, candidates⟩
      else
        []

def isSevenPairs (counts : TileCounts) : Bool :=
  (Tile.all.all (fun tile => counts tile == 0 || counts tile == 2)) &&
    ((Tile.all.filter (fun tile => counts tile == 2)).length == 7)

def isThirteenOrphans (counts : TileCounts) : Bool :=
  let validCounts := Tile.all.all fun tile =>
    if decide tile.IsTerminalOrHonor then counts tile == 1 || counts tile == 2
    else counts tile == 0
  let pairCount := (Tile.all.filter (fun tile => counts tile == 2)).length
  validCounts && pairCount == 1

def thirteenOrphansPair? (counts : TileCounts) : Option Tile :=
  Tile.all.find? (fun tile => counts tile == 2)

def enumerateHandShapes (input : HandEvaluationInput) : List HandShape :=
  let regular := standardShapes input
  if input.hand.fixedMelds.isEmpty then
    let sevenPairs :=
      if isSevenPairs input.hand.normalizedStanding then [.sevenPairs] else []
    let thirteenOrphans :=
      if isThirteenOrphans input.hand.normalizedStanding then
        match thirteenOrphansPair? input.hand.normalizedStanding with
        | some pair => [.thirteenOrphans pair]
        | none => []
      else
        []
    regular ++ sevenPairs ++ thirteenOrphans
  else
    regular

def hasValidPhysicalCopies (hand : HandSnapshot) : Bool :=
  Tile37.all.all (fun tile => hand.occupiedCounts tile ≤ tile.capacity)

def validateHandEvaluationInput
    (input : HandEvaluationInput) : Except HandEvaluationError Unit := do
  if input.hand.fixedMelds.length > 4 ||
      Tile37Counts.total input.hand.standing + 3 * input.hand.fixedMelds.length != 14 then
    throw .invalidHandSize
  if !hasValidPhysicalCopies input.hand then
    throw .invalidTileCounts
  if !input.hand.hasValidMeldCompositions then
    throw .invalidMeldComposition
  if input.hand.standing input.context.winningTile == 0 then
    throw .winningTileMissing
  if !validContext input then
    throw .invalidContext
  if enumerateHandShapes input |>.isEmpty then
    throw .noWinningInterpretation

where
  validContext (input : HandEvaluationInput) : Bool :=
    let context := input.context
    let closed := handIsClosed input.hand
    let noRiichi := context.riichi == .none
    let seatIsEast := context.seatWind == .east
    let hasRiichi := context.riichi != .none
    !(context.ippatsu && noRiichi) &&
    !(context.uraDoraIndicators.length > 0 && noRiichi) &&
    !(hasRiichi && context.doraIndicators.isEmpty) &&
    !(hasRiichi &&
      context.uraDoraIndicators.length != context.doraIndicators.length) &&
    !(context.riichi != .none && !closed) &&
    !(context.haitei && context.method != .tsumo) &&
    !(context.houtei && context.method != .ron) &&
    !(context.haitei && context.rinshan) &&
    !(context.houtei && context.chankan) &&
    !(context.rinshan && context.method != .tsumo) &&
    !(context.chankan && context.method != .ron) &&
    !(context.tenhou && (!seatIsEast || context.method != .tsumo)) &&
    !(context.chiihou && (seatIsEast || context.method != .tsumo)) &&
    !(context.tenhou && context.chiihou) &&
    !(context.haitei && context.houtei)

end MahjongScore
