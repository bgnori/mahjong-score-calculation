module

@[expose] public section

namespace MahjongScore

inductive RonRecipientPolicy where
  | closestWinner
  deriving DecidableEq, Repr, BEq

/-- A selected database row describing how riichi sticks are awarded. -/
structure KyotakuTableRow where
  pointPerStick : Nat
  ronRecipient : RonRecipientPolicy
  deriving DecidableEq, Repr

/-- A selected database row describing honba payments. -/
structure HonbaTableRow where
  ronPerHonba : Nat
  tsumoPerPayerPerHonba : Nat
  ronRecipient : RonRecipientPolicy
  deriving DecidableEq, Repr

def tenhouJantamaYonmaKyotakuRow : KyotakuTableRow :=
  { pointPerStick := 1000, ronRecipient := .closestWinner }

def tenhouJantamaYonmaHonbaRow : HonbaTableRow :=
  { ronPerHonba := 300
    tsumoPerPayerPerHonba := 100
    ronRecipient := .closestWinner }

end MahjongScore
