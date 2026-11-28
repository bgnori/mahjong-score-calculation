module

public import MahjongScore

open MahjongScore

def nonDealerRon : WinSettlementContext :=
  { method := .ron
    winnersByPriority := [.player2]
    discarder := some .player1
    dealer := .player4 }

def dealerRon : WinSettlementContext :=
  { method := .ron
    winnersByPriority := [.player2]
    discarder := some .player1
    dealer := .player2 }

def nonDealerTsumo : WinSettlementContext :=
  { method := .tsumo
    winnersByPriority := [.player3]
    discarder := none
    dealer := .player1 }

def dealerTsumo : WinSettlementContext :=
  { method := .tsumo
    winnersByPriority := [.player4]
    discarder := none
    dealer := .player4 }

def multipleRon : WinSettlementContext :=
  { method := .ron
    winnersByPriority := [.player2, .player3]
    discarder := some .player1
    dealer := .player2 }

example :
    calculateDeltaA { baseValue := 240 } nonDealerRon =
      .ok
        { player1 := -1000
          player2 := 1000
          player3 := 0
          player4 := 0
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaA { baseValue := 240 } dealerRon =
      .ok
        { player1 := -1500
          player2 := 1500
          player3 := 0
          player4 := 0
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaA { baseValue := 240 } nonDealerTsumo =
      .ok
        { player1 := -500
          player2 := -300
          player3 := 1100
          player4 := -300
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaA { baseValue := 2000 } dealerTsumo =
      .ok
        { player1 := -4000
          player2 := -4000
          player3 := -4000
          player4 := 12000
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaA { baseValue := 1000 } multipleRon =
      .ok
        { player1 := -10000
          player2 := 6000
          player3 := 4000
          player4 := 0
          kyotaku := 0 } := by
  rfl

example :
    calculateDeltaA { baseValue := 0 } nonDealerRon =
      .error .invalidHandValue := by
  rfl

example :
    calculateDeltaA { baseValue := 123 } nonDealerRon =
      .error .invalidHandValue := by
  rfl
