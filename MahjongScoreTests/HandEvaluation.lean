module

public import MahjongScore
public meta import MahjongScore.HandEvaluation.Types
public meta import MahjongScore.HandEvaluation.Evaluator
import Mathlib.Data.Fintype.Pi
import Mathlib.Util.AssertNoSorry

open MahjongDomain MahjongScore

assert_no_sorry winningPlacements_selectedComponent
assert_no_sorry winningPlacements_isWinningInterpretation
assert_no_sorry winningPlacements_hand_isWinningInterpretation
assert_no_sorry thirteenOrphansPair?_eq_some_iff
assert_no_sorry enumerateHandShapes_thirteenOrphans_iff_core

namespace LegacySpecialShapes

-- These are the score predicates immediately before migration in d88c468.
private def isSevenPairs (counts : TileCounts) : Bool :=
  (Tile.all.all (fun tile => counts tile == 0 || counts tile == 2)) &&
    ((Tile.all.filter (fun tile => counts tile == 2)).length == 7)

private def isThirteenOrphans (counts : TileCounts) : Bool :=
  let validCounts := Tile.all.all fun tile =>
    if decide tile.IsTerminalOrHonor then counts tile == 1 || counts tile == 2
    else counts tile == 0
  let pairCount := (Tile.all.filter (fun tile => counts tile == 2)).length
  validCounts && pairCount == 1

private theorem pairCount_eq_card (counts : TileCounts) :
    (Tile.all.filter (fun tile => counts tile == 2)).length =
      (Finset.univ.filter (fun tile => counts tile = 2)).card := by
  have nodup : Tile.all.Nodup := by decide
  have all : Tile.all.toFinset = Finset.univ := by
    ext tile
    simp [Tile.mem_all]
  have h := List.toFinset_card_of_nodup
    (nodup.filter (fun tile => counts tile == 2))
  simpa [List.toFinset_filter, all] using h.symm

theorem sevenPairs_eq_core (counts : TileCounts) :
    isSevenPairs counts = TileCounts.isSevenPairs counts := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSevenPairs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, pairCount_eq_card, TileCounts.isSevenPairs_eq_true_iff,
    TileCounts.IsSevenPairs]
  constructor
  · rintro ⟨all, card⟩
    exact ⟨fun tile => all tile (Tile.mem_all tile), card⟩
  · rintro ⟨all, card⟩
    exact ⟨fun tile _ => all tile, card⟩

theorem thirteenOrphans_eq_core (counts : TileCounts) :
    isThirteenOrphans counts = TileCounts.isThirteenOrphans counts := by
  apply Bool.eq_iff_iff.mpr
  simp only [isThirteenOrphans, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    pairCount_eq_card, TileCounts.isThirteenOrphans_eq_true_iff]
  constructor
  · rintro ⟨all, card⟩
    let pairs := Finset.univ.filter (fun tile => counts tile = 2)
    have pairsCard : pairs.card = 1 := card
    obtain ⟨pair, hpairs⟩ := Finset.card_eq_one.mp pairsCard
    have pairCount : counts pair = 2 := by
      have mem : pair ∈ pairs := by rw [hpairs]; simp
      exact (Finset.mem_filter.mp mem).2
    have valid : ∀ tile, if tile ∈ orphanKinds then counts tile = 1 ∨ counts tile = 2
        else counts tile = 0 := by
      intro tile
      have h := all tile (Tile.mem_all tile)
      simpa [mem_orphanKinds, Bool.or_eq_true, beq_iff_eq] using h
    have pairMem : pair ∈ orphanKinds := by
      by_contra notMem
      have zero := valid pair
      simp [notMem] at zero
      omega
    refine ⟨pair, pairMem, ?_⟩
    intro tile
    have hvalid := valid tile
    by_cases same : tile = pair
    · subst tile
      simp [Multiset.count_add, orphanTiles_count, pairMem, pairCount]
    · have notTwo : counts tile ≠ 2 := by
        intro count
        have mem : tile ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, count⟩
        rw [hpairs] at mem
        simp only [Finset.mem_singleton] at mem
        exact same mem
      by_cases orphan : tile ∈ orphanKinds
      · simp [orphan, notTwo] at hvalid
        simp [Multiset.count_add, orphanTiles_count, orphan, same, hvalid]
      · simp [orphan] at hvalid
        simp [Multiset.count_add, orphanTiles_count, orphan, same, hvalid]
  · rintro ⟨pair, pairMem, hc⟩
    have countsEq : ∀ tile, counts tile =
        (if tile ∈ orphanKinds then 1 else 0) + if tile = pair then 1 else 0 := by
      intro tile
      simpa [Multiset.count_add, orphanTiles_count, Multiset.count_singleton] using hc tile
    have card : (Finset.univ.filter (fun tile => counts tile = 2)).card = 1 := by
      have pairs : Finset.univ.filter (fun tile => counts tile = 2) = {pair} := by
        ext tile
        by_cases same : tile = pair
        · subst tile
          simp [countsEq, pairMem]
        · by_cases orphan : tile ∈ orphanKinds <;>
            simp [countsEq, orphan, same]
      simp [pairs]
    refine ⟨?_, card⟩
    intro tile _
    have h := countsEq tile
    by_cases orphan : tile ∈ orphanKinds
    · have terminal := (mem_orphanKinds tile).mp orphan
      by_cases same : tile = pair
      · subst tile
        simp [pairMem] at h
        simp [terminal, h]
      · simp [orphan, same] at h
        simp [terminal, h]
    · have different : tile ≠ pair := by
        intro same
        subst tile
        exact orphan pairMem
      have notTerminal : ¬ tile.IsTerminalOrHonor :=
        fun terminal => orphan ((mem_orphanKinds tile).mpr terminal)
      simp [notTerminal, orphan, different] at h ⊢
      exact h

assert_no_sorry sevenPairs_eq_core
assert_no_sorry thirteenOrphans_eq_core

end LegacySpecialShapes

def evaluationHand (tiles : List Tile37) : HandSnapshot :=
  { standing := Tile37Counts.ofList tiles
    fixedMelds := [] }

def evaluationContext (winningTile : Tile) (method : WinMethod) :
    HandEvaluationContext :=
  { winningTile := .normal winningTile
    prevalentWind := .east
    seatWind := .south
    method
    riichi := .none
    ippatsu := false
    haitei := false
    houtei := false
    rinshan := false
    chankan := false
    tenhou := false
    chiihou := false
    doraIndicators := []
    uraDoraIndicators := [] }

def pinfuTsumoInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m2, .normal m3, .normal m4,
       .normal p2, .normal p3, .normal p4, .normal p5, .normal p5,
       .normal s4, .normal s5, .normal s6, .normal s6, .normal s7, .normal s8]
    context := evaluationContext m2 .tsumo
    rules := commonYonmaRules }

def pinfuRedTsumoInput : HandEvaluationInput :=
  { pinfuTsumoInput with
    hand := evaluationHand
      [.normal m2, .normal m3, .normal m4,
       .normal p2, .normal p3, .normal p4, .normal p5, .akaFive .pin,
       .normal s4, .normal s5, .normal s6, .normal s6, .normal s7, .normal s8] }

def pinfuRonInput : HandEvaluationInput :=
  { pinfuTsumoInput with
    context := evaluationContext m2 .ron }

def openTanyaoInput (openTanyao : Bool) : HandEvaluationInput :=
  { hand :=
      { standing := Tile37Counts.ofList
          [.normal p2, .normal p3, .normal p4,
           .normal s3, .normal s4, .normal s5, .normal s6, .normal s7, .normal s8,
           .normal p5, .normal p5]
        fixedMelds := [.pon m2 .toimen] }
    context := evaluationContext s8 .ron
    rules := { commonYonmaRules with openTanyao } }

def chiitoitsuInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m1, .normal m1, .normal m3, .normal m3,
       .normal p4, .normal p4, .normal p7, .normal p7,
       .normal s2, .normal s2, .normal s4, .normal s4, .normal s6, .normal s6]
    context := evaluationContext m1 .ron
    rules := commonYonmaRules }

def yakuhaiRonInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m1, .normal m2, .normal m3,
       .normal p4, .normal p5, .normal p6,
       .normal s7, .normal s8, .normal s9,
       .normal z5, .normal z5, .normal z5, .normal s2, .normal s2]
    context := evaluationContext z5 .ron
    rules := commonYonmaRules }

def doraOnlyInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m1, .normal m2, .normal m3, .normal m4, .normal m5, .normal m6,
       .normal p1, .normal p2, .normal p3,
       .normal s2, .normal s3, .normal s4, .normal p5, .normal p5]
    context :=
      { evaluationContext m2 .ron with
        doraIndicators := [.normal m1] }
    rules := commonYonmaRules }

def kokushiInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m1, .normal m9, .normal p1, .normal p9,
       .normal s1, .normal s9,
       .normal z1, .normal z2, .normal z3, .normal z4,
       .normal z5, .normal z6, .normal z7, .normal m1]
    context :=
      { evaluationContext m1 .ron with
        doraIndicators := [.normal m9] }
    rules := commonYonmaRules }

example :
    thirteenOrphansPair? kokushiInput.hand.normalizedStanding = some m1 ∧
      .thirteenOrphans m1 ∈ enumerateHandShapes kokushiInput ∧
      .thirteenOrphans z1 ∉ enumerateHandShapes kokushiInput := by
  native_decide

example :
    let input := { kokushiInput with
      hand := evaluationHand
        [.normal m1, .normal m9, .normal p1, .normal p9,
         .normal s1, .normal s9, .normal z1, .normal z2, .normal z3,
         .normal z4, .normal z5, .normal z6, .normal z7, .normal z7] }
    thirteenOrphansPair? input.hand.normalizedStanding = some z7 ∧
      .thirteenOrphans z7 ∈ enumerateHandShapes input ∧
      .thirteenOrphans m1 ∉ enumerateHandShapes input := by
  native_decide

example :
    let input := { kokushiInput with
      hand := { kokushiInput.hand with fixedMelds := [.pon m2 .toimen] } }
    thirteenOrphansPair? input.hand.normalizedStanding = some m1 ∧
      .thirteenOrphans m1 ∉ enumerateHandShapes input ∧
      thirteenOrphansPair? (TileCounts.ofList [m1, m9, z1]) = none := by
  native_decide

def countedYakumanInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m2, .normal m3, .normal m4, .normal m2, .normal m3, .normal m4,
       .normal p5, .normal p6, .normal p7, .normal s6, .normal s7, .normal s8,
       .normal s5, .normal s5]
    context :=
      { evaluationContext m2 .tsumo with
        riichi := .doubleRiichi
        ippatsu := true
        haitei := true
        doraIndicators := [.normal m1, .normal m1, .normal p4]
        uraDoraIndicators := [.normal s2, .normal s2, .normal s2] }
    rules := commonYonmaRules }

def ambiguousMentsuInput : HandEvaluationInput :=
  { hand := evaluationHand
      [.normal m1, .normal m1, .normal m1,
       .normal m2, .normal m2, .normal m2,
       .normal m3, .normal m3, .normal m3,
       .normal p4, .normal p5, .normal p6, .normal s5, .normal s5]
    context := evaluationContext m3 .ron
    rules := commonYonmaRules }

def ambiguousSequence : MentsuCandidate :=
  .shuntsu ⟨.man, ⟨0, by decide⟩⟩

def pinSequence : MentsuCandidate :=
  .shuntsu ⟨.pin, ⟨3, by decide⟩⟩

example :
    standardShapes ambiguousMentsuInput =
      [.standard ⟨⟨s5⟩, [.koutsu m1, .koutsu m2, .koutsu m3, pinSequence]⟩,
       .standard ⟨⟨s5⟩, [ambiguousSequence, ambiguousSequence, ambiguousSequence,
         pinSequence]⟩] := by
  native_decide

example :
    (standardShapes (openTanyaoInput true)).all (fun shape =>
      match shape with
      | .standard decomposition =>
          decomposition.mentsuCandidates.length == 3 &&
            Tile.all.all (fun tile =>
              decomposition.counts tile == (openTanyaoInput true).hand.normalizedStanding tile)
      | _ => false) = true ∧
      (standardShapes (openTanyaoInput true)).length > 0 := by
  native_decide

example :
    let input := { openTanyaoInput true with
      hand := { (openTanyaoInput true).hand with fixedMelds := [.ankan m1] } }
    let shape := HandShape.standard
      ⟨⟨p5⟩, [.shuntsu ⟨.pin, 1⟩, .shuntsu ⟨.sou, 2⟩, .shuntsu ⟨.sou, 5⟩]⟩
    standardShapes input = [shape] ∧
      effectiveMelds input.hand .tsumo shape (.sequence 2 .ryanmen) =
        [.triplet m1 false true, .sequence .pin 1 false false,
         .sequence .sou 2 false false, .sequence .sou 5 false false] := by
  native_decide

example :
    winningPlacements
      (.standard ⟨⟨s5⟩, [ambiguousSequence, ambiguousSequence, .koutsu m3]⟩) m3 =
      [.sequence 0 .penchan, .sequence 1 .penchan, .triplet 2] := by
  native_decide

def overlappingSequenceShape : MentsuHandDecomposition :=
  ⟨⟨z3⟩, [.shuntsu ⟨.man, 0⟩, .shuntsu ⟨.man, 2⟩, .koutsu p7, .koutsu s8]⟩

def overlappingSequenceBefore : TileCounts :=
  TileCounts.ofList [m1, m2, m3, m4, m5, p7, p7, p7, s8, s8, s8, z3, z3]

example :
    winningPlacements (.standard overlappingSequenceShape) m3 =
      [.sequence 0 .penchan, .sequence 1 .ryanmen] ∧
    overlappingSequenceShape.IsWinningInterpretation overlappingSequenceBefore m3
      (.inr (.shuntsu ⟨.man, 0⟩)) ∧
    overlappingSequenceShape.IsWinningInterpretation overlappingSequenceBefore m3
      (.inr (.shuntsu ⟨.man, 2⟩)) ∧
    ¬ overlappingSequenceShape.IsWinningInterpretation overlappingSequenceBefore m3
      (.inr (.shuntsu ⟨.pin, 0⟩)) ∧
    ¬ overlappingSequenceShape.IsWinningInterpretation overlappingSequenceBefore m3
      (.inl ⟨z3⟩) := by
  unfold MentsuHandDecomposition.IsWinningInterpretation
  native_decide

example :
    let shape : MentsuHandDecomposition :=
      ⟨⟨s5⟩, [ambiguousSequence, ambiguousSequence, .koutsu m3]⟩
    (WinningPlacement.sequence 0 .penchan).selectedComponent? shape =
      (WinningPlacement.sequence 1 .penchan).selectedComponent? shape ∧
    (WinningPlacement.sequence 3 .penchan).selectedComponent? shape = none := by
  native_decide

example :
    overlappingSequenceShape.IsWinningInterpretation
      (removeOne overlappingSequenceShape.counts z3) z3 (.inl ⟨z3⟩) ∧
    overlappingSequenceShape.IsWinningInterpretation
      (removeOne overlappingSequenceShape.counts p7) p7 (.inr (.koutsu p7)) ∧
    ¬ overlappingSequenceShape.IsWinningInterpretation
      (removeOne overlappingSequenceShape.counts m9) m9
      (.inr (.shuntsu ⟨.man, 0⟩)) := by
  unfold MentsuHandDecomposition.IsWinningInterpretation
  native_decide

example :
    let input := { openTanyaoInput true with
      hand :=
        { (openTanyaoInput true).hand with
          standing := Tile37Counts.ofList
            [.normal p2, .normal p3, .normal p4,
             .normal s3, .normal s4, .akaFive .sou, .normal s6, .normal s7, .normal s8,
             .normal p5, .normal p5] } }
    let shape : MentsuHandDecomposition :=
      ⟨⟨p5⟩, [.shuntsu ⟨.pin, 1⟩, .shuntsu ⟨.sou, 2⟩, .shuntsu ⟨.sou, 5⟩]⟩
    standardShapes input = [.standard shape] ∧
      Tile.all.all (fun tile => shape.counts tile == input.hand.normalizedStanding tile) ∧
      input.hand.occupiedCounts (.akaFive .sou) = 1 ∧
      input.hand.fixedMelds.length = 1 := by
  native_decide

example :
    effectiveMelds ambiguousMentsuInput.hand .ron
      (.standard ⟨⟨s5⟩, [.koutsu m3, ambiguousSequence]⟩) (.triplet 0) =
      [.triplet m3 true false, .sequence .man ⟨0, by decide⟩ false false] := by
  native_decide

example :
    (evaluateHand pinfuTsumoInput).map
      (fun result => (result.value.han, result.value.fu, result.value.baseValue)) =
      .ok (3, 20, 640) := by
  native_decide

example :
    (evaluateHand pinfuRedTsumoInput).map
      (fun result =>
        (result.value.han, result.value.fu, result.value.doraCount, result.value.baseValue)) =
      .ok (4, 20, 1, 1280) := by
  native_decide

example :
    (evaluateHand pinfuRonInput).map
      (fun result => (result.value.han, result.value.fu, result.value.baseValue)) =
      .ok (2, 30, 480) := by
  native_decide

example :
    (evaluateHand (openTanyaoInput true)).map
      (fun result => (result.value.han, result.value.fu, result.value.baseValue)) =
      .ok (1, 30, 240) := by
  native_decide

example :
    evaluateHand (openTanyaoInput false) = .error .noYaku := by
  native_decide

example :
    (evaluateHand chiitoitsuInput).map
      (fun result => (result.value.han, result.value.fu, result.value.baseValue)) =
      .ok (2, 25, 400) := by
  native_decide

example :
    (evaluateHand yakuhaiRonInput).map
      (fun result => (result.value.han, result.value.fu, result.value.baseValue)) =
      .ok (1, 40, 320) := by
  native_decide

example : evaluateHand doraOnlyInput = .error .noYaku := by
  native_decide

example :
    evaluateHand
      { pinfuTsumoInput with
        context := { pinfuTsumoInput.context with
          riichi := .riichi
          doraIndicators := [.normal m1]
          uraDoraIndicators := [] } } =
      .error .invalidContext := by
  native_decide

example :
    evaluateHand
      { pinfuTsumoInput with
        context := { pinfuTsumoInput.context with winningTile := .normal m1 } } =
      .error .winningTileMissing := by
  native_decide

example :
    (evaluateHand kokushiInput).map
      (fun result =>
        (result.value.han, result.value.doraCount, result.value.yakumanUnits,
          result.value.baseValue, result.value.limit)) =
      .ok (0, 2, 2, 16000, .yakuman 2) := by
  native_decide

example :
    (evaluateHand countedYakumanInput).map
      (fun result =>
        (result.value.han, result.value.yakumanUnits, result.value.doraCount,
          result.value.baseValue, result.value.limit,
          result.value.yaku.any (fun award => award.yaku == Yaku.kazoeYakuman))) =
      .ok (13, 1, 5, 8000, .yakuman 1, true) := by
  native_decide

example :
    (evaluateHand
      { kokushiInput with
        rules := { commonYonmaRules with doubleYakuman := false } }).map
      (fun result => (result.value.yakumanUnits, result.value.baseValue)) =
      .ok (1, 8000) := by
  native_decide

example :
    resolveHandLimit 5 30 0 commonYonmaRules = (.mangan, 2000) := by
  rfl

example :
    resolveHandLimit 4 30 0 commonYonmaRules = (.none, 1920) := by
  rfl

example :
    resolveHandLimit 4 30 0 { commonYonmaRules with kiriageMangan := true } =
      (.mangan, 2000) := by
  rfl

example :
    resolveHandLimit 0 0 2 commonYonmaRules = (.yakuman 2, 16000) := by
  rfl

example :
    resolveHandLimit 13 30 0 { commonYonmaRules with kazoeYakuman := false } =
      (.sanbaiman, 6000) := by
  rfl

example :
    (evaluateHand
      { pinfuRedTsumoInput with
        rules := { commonYonmaRules with akaDora := false } }).map
      (fun result => (result.value.han, result.value.doraCount, result.value.baseValue)) =
      .ok (3, 0, 640) := by
  native_decide
