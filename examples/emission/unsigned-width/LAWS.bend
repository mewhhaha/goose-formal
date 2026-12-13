import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S

def size(+x: Nat) -> Nat:
  S.count(D.encode(10n,B.low(64n,x)))

# Exact number of bytes appended by wb_u for the same argument.
law exact:
  for +x: Nat
  {Model.run(x) == S.word(size(x)) : S.Value}
