import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# The count −5 selects 27. Only the low five input bits survive.
law low_five:
  for +a: Nat
  {Model.run(a) == S.word(B.shift(27n,B.low(5n,a))) : S.Value}
