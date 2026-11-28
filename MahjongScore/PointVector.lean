module

@[expose] public section

namespace MahjongScore

inductive PlayerId where
  | player1
  | player2
  | player3
  | player4
  deriving DecidableEq, Repr, BEq

namespace PlayerId

def all : List PlayerId := [.player1, .player2, .player3, .player4]

end PlayerId

/-- Four stable player balances and the kyotaku balance, all denominated in game points. -/
structure ScoreVector where
  score1 : Int
  score2 : Int
  score3 : Int
  score4 : Int
  kyotakuPointBalance : Int
  deriving DecidableEq, Repr, BEq

/-- A signed point movement over the same five components as `ScoreVector`. -/
structure PointDelta where
  player1 : Int
  player2 : Int
  player3 : Int
  player4 : Int
  kyotaku : Int
  deriving DecidableEq, Repr, BEq

namespace PointDelta

def zero : PointDelta :=
  { player1 := 0, player2 := 0, player3 := 0, player4 := 0, kyotaku := 0 }

def addPlayer (delta : PointDelta) (player : PlayerId) (amount : Int) : PointDelta :=
  match player with
  | .player1 => { delta with player1 := delta.player1 + amount }
  | .player2 => { delta with player2 := delta.player2 + amount }
  | .player3 => { delta with player3 := delta.player3 + amount }
  | .player4 => { delta with player4 := delta.player4 + amount }

def withKyotaku (delta : PointDelta) (amount : Int) : PointDelta :=
  { delta with kyotaku := amount }

def transfer (delta : PointDelta) (payer recipient : PlayerId) (amount : Int) : PointDelta :=
  delta.addPlayer payer (-amount) |>.addPlayer recipient amount

def add (left right : PointDelta) : PointDelta :=
  { player1 := left.player1 + right.player1
    player2 := left.player2 + right.player2
    player3 := left.player3 + right.player3
    player4 := left.player4 + right.player4
    kyotaku := left.kyotaku + right.kyotaku }

def total (delta : PointDelta) : Int :=
  delta.player1 + delta.player2 + delta.player3 + delta.player4 + delta.kyotaku

end PointDelta

namespace ScoreVector

def applyDelta (score : ScoreVector) (delta : PointDelta) : ScoreVector :=
  { score1 := score.score1 + delta.player1
    score2 := score.score2 + delta.player2
    score3 := score.score3 + delta.player3
    score4 := score.score4 + delta.player4
    kyotakuPointBalance := score.kyotakuPointBalance + delta.kyotaku }

end ScoreVector

end MahjongScore
