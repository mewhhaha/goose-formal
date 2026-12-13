import Base
import ./Semantics.bend as S
import ./Endian.bend as E
import ./Model.bend as Model

def little() -> Bool: False{}
def width() -> Nat: 4n

law decode_field:
  for +xs: List<&2, Nat>
  for +pos: Nat
  {Model.run(xs, pos) == S.within(E.fits(width(), xs, pos),
    S.word(E.decode(E.digits(little(), width(), xs, pos)))) : S.Value}
