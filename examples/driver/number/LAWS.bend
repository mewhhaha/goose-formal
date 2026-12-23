import Base
import ./Semantics.bend as S
import ./DecimalText.bend as T
import ./Model.bend as Model

# A number must fill the whole text. An empty text, a byte that is not a
# digit or a value of 2^63 or more is a failure.
def expected(+xs: List<&2,Nat>) -> S.Atom:
  T.whole(T.signed(xs),0n,False{})

law read_exactly:
  for +xs: List<&2,Nat>
  {Model.run(xs) == S.Good{expected(xs)} : S.Value}
