import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DecimalText.bend as T
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Capture.bend as C
import ./Goose.bend as G

# A cursor at or past the end reads nothing. The comparison is signed, so
# this includes every position for a logical length of 2^63 or more.
def text(+xs: List<&2,Nat>, +v: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.compare(v,S.count(xs))),T.drop(v,xs),Nil{})

# The cursor ends just after the digits that make up the result. On a
# value of 2^63 or more it stops at the digit that would exceed the range.
def expected(+xs: List<&2,Nat>, +pos: Nat) -> S.Atom:
  +v = S.bits64(pos)
  T.number(text(xs,v),0n,v,False{})

law read_decimal:
  for +xs: List<&2,Nat>
  for +pos: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos) == S.Good{expected(xs,pos)} : S.Value}
