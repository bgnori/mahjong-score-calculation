module

public import MahjongScore

open MahjongScore

def doubleRon : WinSettlementContext :=
  { method := .ron
    winnersByPriority := [.player3, .player2]
    discarder := some .player1
    dealer := .player4 }

def tsumo : WinSettlementContext :=
  { method := .tsumo
    winnersByPriority := [.player4]
    discarder := none
    dealer := .player1 }

example :
    calculateDeltaB tenhouJantamaYonmaKyotakuRow 3000 doubleRon =
      .ok
        { player1 := 0
          player2 := 0
          player3 := 3000
          player4 := 0
          kyotaku := -3000 } := by
  rfl

example :
    calculateDeltaB tenhouJantamaYonmaKyotakuRow 1500 doubleRon =
      .error .invalidKyotakuBalance := by
  rfl

example :
    calculateDeltaB tenhouJantamaYonmaKyotakuRow (-1000) doubleRon =
      .error .invalidKyotakuBalance := by
  rfl

example :
    calculateDeltaC tenhouJantamaYonmaHonbaRow 2 doubleRon =
      .ok
        { player1 := -600
          player2 := 0
          player3 := 600
          player4 := 0
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaC tenhouJantamaYonmaHonbaRow 1
      { method := .ron, winnersByPriority := [.player1], discarder := some .player1,
        dealer := .player4 } =
      .error .discarderIsWinner := by
  rfl

example :
    calculateDeltaC tenhouJantamaYonmaHonbaRow 2 tsumo =
      .ok
        { player1 := -200
          player2 := -200
          player3 := -200
          player4 := 600
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaB tenhouJantamaYonmaKyotakuRow 1000
      { method := .ron, winnersByPriority := [], discarder := some .player1,
        dealer := .player4 } =
      .error .noWinners := by
  rfl
