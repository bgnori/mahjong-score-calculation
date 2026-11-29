module

public import MahjongScore.HandEvaluation.Shape

@[expose] public section

namespace MahjongScore

open MahjongDomain

inductive SequenceWait where
  | ryanmen
  | kanchan
  | penchan
  deriving DecidableEq, Repr, BEq

inductive WinningPlacement where
  | pair
  | sequence (index : Nat) (wait : SequenceWait)
  | triplet (index : Nat)
  deriving DecidableEq, Repr, BEq

def isGreen : Tile → Bool
  | .honor rank => rank.val == 5
  | .suited .sou rank =>
      rank.val == 1 || rank.val == 2 || rank.val == 3 ||
        rank.val == 5 || rank.val == 7
  | .suited .man _ => false
  | .suited .pin _ => false

def countDoraIndicators (hand : HandSnapshot) (indicators : List Tile37) : Nat :=
  indicators.foldl
    (fun count indicator =>
      count + hand.normalizedOccupiedCounts (Tile.doraAfter indicator.normalized))
    0

def countAkaDora (hand : HandSnapshot) : Nat :=
  hand.occupiedCounts (.akaFive .man) +
    hand.occupiedCounts (.akaFive .pin) +
    hand.occupiedCounts (.akaFive .sou)

def countAllDora
    (hand : HandSnapshot)
    (context : HandEvaluationContext)
    (rules : ScoringRules) : Nat :=
  countDoraIndicators hand context.doraIndicators +
    countDoraIndicators hand context.uraDoraIndicators +
    if rules.akaDora then countAkaDora hand else 0

def sequenceWinningWait
    (suit : Suit) (start : Fin 7) (winningTile : Tile) : Option SequenceWait :=
  match winningTile with
  | .suited winningSuit rank =>
      if winningSuit != suit then
        none
      else if rank.val < start.val || rank.val > start.val + 2 then
        none
      else if rank.val == start.val + 1 then
        some .kanchan
      else if
        (start.val == 0 && rank.val == 2) ||
        (start.val == 6 && rank.val == 6) then
        some .penchan
      else
        some .ryanmen
  | .honor _ => none

def placementsOnMelds :
    Nat → List MentsuCandidate → Tile → List WinningPlacement
  | _, [], _ => []
  | index, meld :: rest, tile =>
      let here :=
        match meld with
        | .shuntsu sequence =>
            match sequenceWinningWait sequence.suit sequence.start tile with
            | some wait => [.sequence index wait]
            | none => []
        | .koutsu meldTile =>
            if tile == meldTile then [.triplet index] else []
      here ++ placementsOnMelds (index + 1) rest tile

def winningPlacements (shape : HandShape) (winningTile : Tile) :
    List WinningPlacement :=
  match shape with
  | .standard decomposition =>
      (if decomposition.pair.tile == winningTile then [.pair] else []) ++
        placementsOnMelds 0 decomposition.mentsuCandidates winningTile
  | .sevenPairs => [.pair]
  | .thirteenOrphans _ => [.pair]

def ScoringMeld.asOpen : ScoringMeld → ScoringMeld
  | .sequence suit start _ isKan => .sequence suit start true isKan
  | .triplet tile _ isKan => .triplet tile true isKan

def effectiveConcealedMelds
    (method : WinMethod)
    (placement : WinningPlacement) :
    Nat → List ScoringMeld → List ScoringMeld
  | _, [] => []
  | index, meld :: rest =>
      let isRonCompletedTriplet :=
        method == .ron && placement == .triplet index
      (if isRonCompletedTriplet then meld.asOpen else meld) ::
        effectiveConcealedMelds method placement (index + 1) rest

def effectiveMelds
    (hand : HandSnapshot)
    (method : WinMethod)
    (shape : HandShape)
    (placement : WinningPlacement) : List ScoringMeld :=
  match shape with
  | .standard decomposition =>
      fixedScoringMelds hand ++
        effectiveConcealedMelds method placement 0
          (decomposition.mentsuCandidates.map ScoringMeld.ofCandidate)
  | .sevenPairs | .thirteenOrphans _ => []

def shapePair? : HandShape → Option Tile
  | .standard decomposition => some decomposition.pair.tile
  | .thirteenOrphans pair => some pair
  | .sevenPairs => none

end MahjongScore
