import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.bucket(x,y,count,ok):
  +x = x
  +y = y
  +count = count
  I.slot(Model.run(x,y,count),
    K.shift_xor(64n,29n,K.initial(64n,K.first(),K.second(),S.bits64(x),S.bits64(y))),
    K.pair(64n,K.first(),K.second(),29n,S.bits64(x),S.bits64(y)),
    S.bits64(count),{==},
    K.two(64n,K.first(),K.second(),29n,S.bits64(x),S.bits64(y)),ok)

def Safety.total(x,y,count,ok):
  +x = x
  +y = y
  +count = count
  I.witness(Model.run(x,y,count),64n,
    K.pair(64n,K.first(),K.second(),29n,S.bits64(x),S.bits64(y)),S.bits64(count),
    L.bucket(x,y,count,ok))

def Safety.satisfiable():
  (0n,(0n,(1n,{==})))
