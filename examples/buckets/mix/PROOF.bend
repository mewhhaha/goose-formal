import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Mix.bend as M
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.mix(a,b):
  %M.from_seed(63n,K.prime(),29n,K.seed(),a,[b]) : {Model.run(a,b) == _ : S.Value}
  {==}

def Safety.total(a,b):
  +a = a
  +b = b
  K.witness(Model.run(a,b),B.half(M.fold([a,b],64n,B.value(K.prime()),29n,B.value(K.seed()))),L.mix(a,b))
