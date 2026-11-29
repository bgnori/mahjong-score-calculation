module

public import MahjongScore.HandEvaluation.Shape

@[expose] public section

namespace MahjongScore

open MahjongDomain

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

def placementsOnMelds :
    Nat → List MentsuCandidate → Tile → List WinningPlacement
  | _, [], _ => []
  | index, meld :: rest, tile =>
      let here :=
        match meld with
        | .shuntsu sequence =>
            match sequence.winningWait tile with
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

/-- Project a placement to a component without validating its constructor or wait.
The placement itself retains the occurrence index and sequence wait. -/
def WinningPlacement.selectedComponent?
    (placement : WinningPlacement) (decomposition : MentsuHandDecomposition) :
    Option (Pair ⊕ MentsuCandidate) :=
  match placement with
  | .pair => some (.inl decomposition.pair)
  | .sequence index _ | .triplet index =>
      (decomposition.mentsuCandidates[index]?).map .inr

private theorem placementsOnMelds_sound
    (melds : List MentsuCandidate) (offset : Nat) (tile : Tile)
    (placement : WinningPlacement)
    (h : placement ∈ placementsOnMelds offset melds tile) :
    ∃ index candidate,
      (placement = .triplet index ∨ ∃ wait, placement = .sequence index wait) ∧
      offset ≤ index ∧ melds[index - offset]? = some candidate ∧ tile ∈ candidate.tiles := by
  induction melds generalizing offset with
  | nil => simp [placementsOnMelds] at h
  | cons meld rest ih =>
      simp only [placementsOnMelds, List.mem_append] at h
      rcases h with here | later
      · cases meld with
        | shuntsu sequence =>
            cases hw : sequence.winningWait tile with
            | none => simp [hw] at here
            | some wait =>
                simp only [hw, List.mem_singleton] at here
                subst placement
                refine ⟨offset, .shuntsu sequence, Or.inr ⟨wait, rfl⟩, le_refl _, ?_, ?_⟩
                · simp
                · exact (Shuntsu.winningWait_isSome_iff sequence tile).mp (by simp [hw])
        | koutsu meldTile =>
            by_cases equal : tile = meldTile
            · simp [equal] at here
              subst placement
              subst tile
              refine ⟨offset, .koutsu meldTile, Or.inl rfl, le_refl _, ?_, ?_⟩
              · simp
              · simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles]
            · simp [equal] at here
      · obtain ⟨index, candidate, shape, bound, lookup, member⟩ := ih (offset + 1) later
        refine ⟨index, candidate, shape, by omega, ?_, member⟩
        have indexEq : index - offset = (index - (offset + 1)) + 1 := by omega
        simpa [indexEq] using lookup

theorem winningPlacements_selectedComponent
    (decomposition : MentsuHandDecomposition) (tile : Tile)
    (placement : WinningPlacement)
    (h : placement ∈ winningPlacements (.standard decomposition) tile) :
    ∃ selected, placement.selectedComponent? decomposition = some selected ∧
      (match selected with
       | .inl pair => pair = decomposition.pair ∧ tile ∈ pair.tiles
       | .inr candidate => candidate ∈ decomposition.mentsuCandidates ∧ tile ∈ candidate.tiles) := by
  simp only [winningPlacements, List.mem_append] at h
  rcases h with pair | meld
  · split at pair
    · simp only [List.mem_singleton] at pair
      subst placement
      rename_i heq
      have equal : decomposition.pair.tile = tile := by simpa using heq
      subst tile
      refine ⟨.inl decomposition.pair, rfl, rfl, ?_⟩
      simp [Pair.tiles, Pair.orderedTiles]
    · simp at pair
  · obtain ⟨index, candidate, shape, _, lookup, member⟩ :=
      placementsOnMelds_sound decomposition.mentsuCandidates 0 tile placement meld
    simp only [Nat.sub_zero] at lookup
    have mem : candidate ∈ decomposition.mentsuCandidates := List.mem_of_getElem? lookup
    rcases shape with eq | ⟨wait, eq⟩ <;> subst placement
    · exact ⟨.inr candidate, by simp [WinningPlacement.selectedComponent?, lookup], mem, member⟩
    · exact ⟨.inr candidate, by simp [WinningPlacement.selectedComponent?, lookup], mem, member⟩

theorem winningPlacements_isWinningInterpretation
    (decomposition : MentsuHandDecomposition) (before : TileCounts) (tile : Tile)
    (counts : ∀ t, decomposition.counts t = before t + if t = tile then 1 else 0)
    (placement : WinningPlacement)
    (h : placement ∈ winningPlacements (.standard decomposition) tile) :
    ∃ selected, placement.selectedComponent? decomposition = some selected ∧
      decomposition.IsWinningInterpretation before tile selected := by
  obtain ⟨selected, selectedEq, selectedValid⟩ :=
    winningPlacements_selectedComponent decomposition tile placement h
  exact ⟨selected, selectedEq, selectedValid, counts⟩

theorem winningPlacements_hand_isWinningInterpretation
    (hand : HandSnapshot) (decomposition : MentsuHandDecomposition) (tile : Tile)
    (counts : decomposition.counts = hand.normalizedStanding)
    (present : 0 < hand.normalizedStanding tile)
    (placement : WinningPlacement)
    (h : placement ∈ winningPlacements (.standard decomposition) tile) :
    ∃ selected, placement.selectedComponent? decomposition = some selected ∧
      decomposition.IsWinningInterpretation (removeOne hand.normalizedStanding tile)
        tile selected := by
  apply winningPlacements_isWinningInterpretation decomposition _ tile _ placement h
  intro t
  rw [counts]
  by_cases equal : t = tile
  · subst t
    simp [removeOne, removeCopies]
    omega
  · simp [removeOne, removeCopies, equal]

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
