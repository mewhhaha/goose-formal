import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

def little() -> Bool: False{}
def width() -> Nat: 8n
def extend() -> Nat: 0n

law read_and_advance:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.cursor(little(), width(), extend(), xs, pos)} : S.Value}
