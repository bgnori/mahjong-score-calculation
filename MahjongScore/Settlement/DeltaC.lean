module

public import MahjongScore.Settlement.Context
public import MahjongScore.Settlement.Rules

@[expose] public section

namespace MahjongScore

/-- Apply the selected honba row, assigning a ron payment to its priority winner. -/
def calculateDeltaC
    (row : HonbaTableRow)
    (honbaCount : Nat)
    (context : WinSettlementContext) : Except SettlementError PointDelta := do
  let winner ←
    match row.ronRecipient with
    | .closestWinner => context.priorityWinner
  match context.method with
  | .ron =>
      match context.discarder with
      | some discarder =>
          let amount : Int := Int.ofNat (honbaCount * row.ronPerHonba)
          return PointDelta.zero.transfer discarder winner amount
      | none =>
          throw .missingDiscarder
  | .tsumo =>
      let amount : Int := Int.ofNat (honbaCount * row.tsumoPerPayerPerHonba)
      return PlayerId.all.foldl
        (fun delta payer =>
          if payer == winner then delta else delta.transfer payer winner amount)
        PointDelta.zero

end MahjongScore
