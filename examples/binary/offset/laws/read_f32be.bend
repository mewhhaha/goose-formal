import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

def little() -> Bool: False{}
def width() -> Nat: 4n
def format() -> E.Format: E.IEEE{32n}

def offset(+xs: List<&2, Nat>, +i: Nat) -> S.Value:
  Model.run(xs, i)

law read_bits:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.field(little(), width(), format(), xs, pos)} : S.Value}
