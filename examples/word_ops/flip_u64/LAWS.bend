import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TwoBits.bend as T

law complement:
  for +x: Nat
  {Model.run(x) == S.word(B.value(B.xor(B.digits(64n,x),T.ones(64n)))) : S.Value}
