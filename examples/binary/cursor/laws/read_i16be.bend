import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

def little() -> Bool: False{}
def width() -> Nat: 2n
def format() -> E.Format: E.Signed{16n}

def offset(+xs: List<&2, Nat>, +i: Nat) -> S.Value:
  Model.callee0(S.view(xs), S.word(i))

law read_and_advance:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.cursor(little(), width(), format(), xs, pos)} : S.Value}
