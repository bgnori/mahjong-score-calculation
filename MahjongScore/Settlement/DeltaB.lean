module

public import MahjongScore.Settlement.Context
public import MahjongScore.Settlement.Rules

@[expose] public section

namespace MahjongScore

/-- Move the entire kyotaku balance to the priority winner. -/
def calculateDeltaB
    (row : KyotakuTableRow)
    (kyotakuPointBalance : Int)
    (context : WinSettlementContext) : Except SettlementError PointDelta := do
  if row.pointPerStick == 0 then
    throw .invalidKyotakuTableRow
  if kyotakuPointBalance < 0 then
    throw .invalidKyotakuBalance
  if kyotakuPointBalance.toNat % row.pointPerStick != 0 then
    throw .invalidKyotakuBalance
  let winner ← context.priorityWinner
  match row.ronRecipient with
  | .closestWinner =>
      return (PointDelta.zero
        |>.addPlayer winner kyotakuPointBalance
        |>.withKyotaku (-kyotakuPointBalance))

end MahjongScore
