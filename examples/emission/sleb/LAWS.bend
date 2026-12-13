import Base
import ./Bits.bend as B
import ./Complement.bend as C
import ./Sleb.bend as T
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def bytes(result: S.Value) -> List<&2,Nat>:
  match result:
    case S.Good{S.Buffer{prefix,tail}}:
      tail
    case _:
      Nil{}

# The sign bit comes from position 63 and the last group must carry it.
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,T.bytes(x)}} : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +x: Nat
  {T.read64(bytes(Model.run(xs,x))) == Some{B.low(64n,x)} : Maybe<&2,Nat>}

law minimal:
  for +xs: List<&2,Nat>
  for +x: Nat
  T.Shortest(S.count(bytes(Model.run(xs,x))),C.word(64n,B.test(63n,x),x))

law capacity:
  for +xs: List<&2,Nat>
  for +x: Nat
  Z.Below(S.count(bytes(Model.run(xs,x))),11n)
