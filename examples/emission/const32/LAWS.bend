import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./Sleb.bend as T
import ./Model.bend as Model

def immediate(value: S.Value) -> List<&2,Nat>:
  match value:
    case S.Good{S.Buffer{_,65n <> bytes}}: bytes
    case _: Nil{}

law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,65n <> K.bytes(K.wide(x))}} : S.Value}

# The canonical signed LEB law applies to all inputs after wrapping to i32.
law instruction:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,65n <> T.bytes(K.wide(x))}} : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +x: Nat
  {T.read64(immediate(Model.run(xs,x))) == Some{K.wide(x)} : Maybe<&2,Nat>}
