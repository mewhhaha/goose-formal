import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./Sleb.bend as T
import ./Model.bend as Model

def immediate(value: S.Value) -> List<&2,Nat>:
  match value:
    case S.Good{S.Buffer{_,66n <> bytes}}: bytes
    case _: Nil{}

law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,66n <> K.bytes(x)}} : S.Value}

# The canonical signed LEB law applies to each of the 2^64 possible i64 words.
law instruction:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,B.low(64n,x)) == S.Good{S.Buffer{xs,66n <> T.bytes(B.low(64n,x))}} : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +x: Nat
  {T.read64(immediate(Model.run(xs,B.low(64n,x)))) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
