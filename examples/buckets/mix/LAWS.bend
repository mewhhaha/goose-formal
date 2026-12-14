import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Mix.bend as M
import ./Model.bend as Model
import ./Semantics.bend as S

law mix:
  for +a: Nat
  for +b: Nat
  {Model.run(a,b) == S.word(B.half(M.fold([a,b],64n,B.value(K.prime()),29n,B.value(K.seed())))) : S.Value}
