import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

law low_nibble:
  for +a: Nat
  {Model.run(a) == S.word(B.shift(4n,B.low(4n,a))) : S.Value}
