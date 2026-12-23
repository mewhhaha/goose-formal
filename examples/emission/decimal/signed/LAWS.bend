import Base
import ./Bits.bend as B
import ./DecimalSigned.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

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
  {Model.run(xs,x) == S.Good{S.Buffer{xs,S.signed_digits(B.low(64n,x))}} : S.Value}

# A set sign bit gives a minus sign and the digits of the magnitude.
# This includes the signed minimum, whose magnitude is not an i64.
law reads:
  for +xs: List<&2,Nat>
  for +x: Nat
  D.Reads(64n,Z.high(63n,B.low(64n,x)),B.low(64n,x),bytes(Model.run(xs,x)))
