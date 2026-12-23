import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DecimalText.bend as T
import ./Model.bend as Model

# The length is compared as a signed word, so a logical length of 2^63
# or more reads as an empty text.
def text(+xs: List<&2,Nat>) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.compare(0n,S.count(xs))),xs,Nil{})

# A number must fill the whole text. An empty text, a byte that is not a
# digit or a value of 2^63 or more is a failure.
def expected(+xs: List<&2,Nat>) -> S.Atom:
  T.whole(text(xs),0n,False{})

law read_exactly:
  for +xs: List<&2,Nat>
  {Model.run(xs) == S.Good{expected(xs)} : S.Value}
