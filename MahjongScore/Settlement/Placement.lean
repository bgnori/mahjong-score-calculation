module

public import MahjongScore.PointVector

@[expose] public section

namespace MahjongScore

/-- Order the four players from first to fourth by descending score. Ties use
the initial wind order, starting at `initialDealer` and following `PlayerId.all`
cyclically. Player IDs must be assigned in seating order. Kyotaku is not ranked. -/
def rankByScoreFromInitialDealer (score : ScoreVector) (initialDealer : PlayerId) : List PlayerId :=
  let scoreFor : PlayerId → Int
    | .player1 => score.score1
    | .player2 => score.score2
    | .player3 => score.score3
    | .player4 => score.score4
  let beforeDealer := PlayerId.all.takeWhile (· != initialDealer)
  let windOrder := PlayerId.all.drop beforeDealer.length ++ beforeDealer
  (windOrder.zipIdx.mergeSort fun (left, li) (right, ri) =>
    scoreFor left > scoreFor right || (scoreFor left == scoreFor right && li <= ri)).map Prod.fst

end MahjongScore
