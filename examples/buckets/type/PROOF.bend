import Base
import ./Bits.bend as B
import ./Mix.bend as M
import ./Bucket.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Safety.bend as Safety
import ./TypeHash.bend as T

def L.hash(k,e,c,f,d):
  +k = k
  +e = e
  +c = c
  +f = f
  +d = d
  %T.sound(k,e,c,f,d,0n) : {Model.run(k,e,c,f,d) == _ : S.Value}
  {==}

def Safety.total(k,e,c,f,d):
  +k = k
  +e = e
  +c = c
  +f = f
  +d = d
  K.witness(Model.run(k,e,c,f,d),
    B.half(M.fold([k,e,c,f,T.last(Nat.is_eq(k,5n),d,0n)],64n,
      B.value(K.prime()),29n,B.value(K.seed()))),L.hash(k,e,c,f,d))
