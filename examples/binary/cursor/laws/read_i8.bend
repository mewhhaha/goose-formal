import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

def little() -> Bool: True{}
def width() -> Nat: 1n
def extend() -> Nat: 8n

law read_and_advance:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.cursor(little(), width(), extend(), xs, pos)} : S.Value}
