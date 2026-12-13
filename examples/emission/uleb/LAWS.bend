import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def bytes(result: S.Value) -> List<&2,Nat>:
  match result:
    case S.Good{S.Buffer{prefix,tail}}:
      tail
    case _:
      Nil{}

# The signed Goose argument is treated as an unsigned i64 bit pattern.
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +x: Nat
  {D.decode(bytes(Model.run(xs,x))) == Some{B.low(64n,x)} : Maybe<&2,Nat>}

law minimal:
  for +xs: List<&2,Nat>
  for +x: Nat
  D.Shortest(S.count(bytes(Model.run(xs,x))),B.low(64n,x))

law capacity:
  for +xs: List<&2,Nat>
  for +x: Nat
  Z.Below(S.count(bytes(Model.run(xs,x))),11n)
