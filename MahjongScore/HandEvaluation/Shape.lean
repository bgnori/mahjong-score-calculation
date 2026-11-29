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

def thirteenOrphansPair? (counts : TileCounts) : Option Tile :=
  Tile.all.find? (fun tile => counts tile == 2)

/-- On a thirteen-orphans configuration, extraction returns exactly its unique pair. -/
theorem thirteenOrphansPair?_eq_some_iff
    (counts : TileCounts) (complete : counts.IsThirteenOrphans) (pair : Tile) :
    thirteenOrphansPair? counts = some pair ↔ counts pair = 2 := by
  obtain ⟨unique, _, uniqueCount⟩ := complete.exists_unique_pair
  have present : (thirteenOrphansPair? counts).isSome = true := by
    simp only [thirteenOrphansPair?, List.find?_isSome, beq_iff_eq]
    exact ⟨unique, Tile.mem_all unique, (uniqueCount unique).mpr rfl⟩
  cases found : thirteenOrphansPair? counts with
  | none => simp [found] at present
  | some extracted =>
      have count : counts extracted = 2 := by
        have h := List.find?_some found
        simpa using h
      have same : extracted = unique := (uniqueCount extracted).mp count
      simpa [uniqueCount pair, same] using (eq_comm (a := unique) (b := pair))

def enumerateHandShapes (input : HandEvaluationInput) : List HandShape :=
  let regular := standardShapes input
  if input.hand.fixedMelds.isEmpty then
    let sevenPairs :=
      if TileCounts.isSevenPairs input.hand.normalizedStanding then [.sevenPairs] else []
    let thirteenOrphans :=
      if TileCounts.isThirteenOrphans input.hand.normalizedStanding then
        match thirteenOrphansPair? input.hand.normalizedStanding with
        | some pair => [.thirteenOrphans pair]
        | none => []
      else
        []
    regular ++ sevenPairs ++ thirteenOrphans
  else
    regular

theorem not_sevenPairs_mem_standardShapes
    (input : HandEvaluationInput) :
    .sevenPairs ∉ standardShapes input := by
  unfold standardShapes
  simp

theorem not_thirteenOrphans_mem_standardShapes
    (input : HandEvaluationInput) (pair : Tile) :
    .thirteenOrphans pair ∉ standardShapes input := by
  unfold standardShapes
  simp

theorem enumerateHandShapes_thirteenOrphans_iff_core
    (input : HandEvaluationInput) (pair : Tile) :
    .thirteenOrphans pair ∈ enumerateHandShapes input ↔
      input.hand.fixedMelds.isEmpty ∧
        TileCounts.IsThirteenOrphans input.hand.normalizedStanding ∧
        input.hand.normalizedStanding pair = 2 := by
  by_cases fixed : input.hand.fixedMelds.isEmpty
  · by_cases complete : input.hand.normalizedStanding.IsThirteenOrphans
    · have hbool : input.hand.normalizedStanding.isThirteenOrphans = true :=
        (TileCounts.isThirteenOrphans_eq_true_iff _).mpr complete
      have hpair := thirteenOrphansPair?_eq_some_iff
        input.hand.normalizedStanding complete pair
      cases found : thirteenOrphansPair? input.hand.normalizedStanding with
      | none =>
          simp [enumerateHandShapes, fixed, hbool, complete, found,
            not_thirteenOrphans_mem_standardShapes] at hpair ⊢
          exact hpair
      | some extracted =>
          simp [enumerateHandShapes, fixed, hbool, complete, found,
            not_thirteenOrphans_mem_standardShapes] at hpair ⊢
          exact ⟨fun h => hpair.mp h.symm, fun h => (hpair.mpr h).symm⟩
    · have hbool : input.hand.normalizedStanding.isThirteenOrphans = false := by
        cases h : input.hand.normalizedStanding.isThirteenOrphans
        · rfl
        · exact False.elim (complete ((TileCounts.isThirteenOrphans_eq_true_iff _).mp h))
      simp [enumerateHandShapes, fixed, hbool, complete,
        not_thirteenOrphans_mem_standardShapes]
  · simp [enumerateHandShapes, fixed, not_thirteenOrphans_mem_standardShapes]

theorem enumerateHandShapes_sevenPairs_iff_core
    (input : HandEvaluationInput) :
    .sevenPairs ∈ enumerateHandShapes input ↔
      input.hand.fixedMelds.isEmpty ∧
        TileCounts.IsSevenPairs input.hand.normalizedStanding := by
  unfold enumerateHandShapes
  by_cases hfixed : input.hand.fixedMelds.isEmpty
  · rw [if_pos hfixed]
    cases hseven : TileCounts.isSevenPairs input.hand.normalizedStanding
    · constructor
      · intro hmem
        cases horphans :
            TileCounts.isThirteenOrphans input.hand.normalizedStanding <;>
          cases hpair : thirteenOrphansPair? input.hand.normalizedStanding <;>
          simp [hfixed, hseven, horphans, hpair,
            not_sevenPairs_mem_standardShapes] at hmem
      · rintro ⟨_, hp⟩
        have ht : TileCounts.isSevenPairs input.hand.normalizedStanding = true :=
          (TileCounts.isSevenPairs_eq_true_iff _).mpr hp
        rw [hseven] at ht
        contradiction
    · constructor
      · intro _
        refine ⟨hfixed, ?_⟩
        exact (TileCounts.isSevenPairs_eq_true_iff _).mp hseven
      · rintro ⟨_, hp⟩
        simp [hfixed, hseven, not_sevenPairs_mem_standardShapes]
  · simp [hfixed, not_sevenPairs_mem_standardShapes]

def validateHandEvaluationInput
    (input : HandEvaluationInput) : Except HandEvaluationError Unit := do
  if input.hand.fixedMelds.length > 4 ||
      Tile37Counts.total input.hand.standing + 3 * input.hand.fixedMelds.length != 14 then
    throw .invalidHandSize
  if !decide input.hand.hasValidPhysicalCopies then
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
