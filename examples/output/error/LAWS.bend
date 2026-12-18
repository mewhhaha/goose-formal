import Base
import ./Semantics.bend as S
import ./Model.bend as M

# One diagnostic on stderr preserves every byte of the supplied message.
def write(data: List<&2,Nat>,tail: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.bit(True{}),S.view(data)),tail)

law diagnostic:
  for +msg: List<&2,Nat>
  {M.run(msg) == write([103n,111n,111n,115n,101n,119n,58n,32n],write(msg,write([10n],S.bit(True{})))) : S.Value}
