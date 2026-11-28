module

@[expose] public section

namespace MahjongScore

/--
The resolved base value used for payment calculation, after han/fu limits have been applied.
HandSnapshot evaluation will construct this value in a later stage.
-/
structure HandValue where
  baseValue : Nat
  deriving DecidableEq, Repr, BEq

end MahjongScore
