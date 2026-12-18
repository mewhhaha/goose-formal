import Base
import ./Semantics.bend as S
import ./Model.bend as M

def write(error: Bool,data: List<&2,Nat>,tail: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.bit(error),S.view(data)),tail)

law ordered:
  for +message: List<&2,Nat>
  {M.run(message) == write(False{},message,write(True{},[33n,10n],S.bit(True{}))) : S.Value}
