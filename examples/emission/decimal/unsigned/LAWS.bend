import Base
import ./Bits.bend as B
import ./DecimalWrite.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S

def bytes(result: S.Value) -> List<&2,Nat>:
  match result:
    case S.Good{S.Buffer{prefix,tail}}:
      tail
    case _:
      Nil{}

# The original buffer is kept and exactly these bytes are appended.
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,D.text(B.low(64n,x))}} : S.Value}

# At most twenty ASCII digits, which read back as the word in base ten.
# Zero is one digit. Every other word has a nonzero leading digit.
law canonical:
  for +xs: List<&2,Nat>
  for +x: Nat
  D.Canonical(20n,B.low(64n,x),B.low(64n,x),bytes(Model.run(xs,x)))
