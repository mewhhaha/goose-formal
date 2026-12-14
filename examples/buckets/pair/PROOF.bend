import Base
import ./Bucket.bend as K
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Safety.bend as Safety

def L.bucket(x,y,mask,ok):
  %K.pair_checked(63n,K.first(),K.second(),29n,x,y,mask,ok) : {Model.run(x,y,mask) == _ : S.Value}
  {==}

def Safety.total(x,y,mask,ok):
  +x = x
  +y = y
  +mask = mask
  K.witness(Model.run(x,y,mask),K.select(64n,K.pair(64n,K.first(),K.second(),29n,x,y),mask),
    L.bucket(x,y,mask,ok))

def Safety.satisfiable():
  (0n,(0n,(0n,{==})))
