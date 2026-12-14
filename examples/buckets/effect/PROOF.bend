import Base
import ./Bucket.bend as K
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Safety.bend as Safety

def L.bucket(x,mask,ok):
  %K.single_checked(63n,31n,K.first(),x,mask,ok) : {Model.run(x,mask) == _ : S.Value}
  {==}

def Safety.total(x,mask,ok):
  +x = x
  +mask = mask
  K.witness(Model.run(x,mask),K.select(64n,K.single(64n,31n,K.first(),x),mask),
    L.bucket(x,mask,ok))

def Safety.satisfiable():
  (0n,(0n,{==}))
