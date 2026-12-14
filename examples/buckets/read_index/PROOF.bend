import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.bucket(x,y,z,count,ok):
  +x = x
  +y = y
  +z = z
  +count = count
  I.slot(Model.run(x,y,z,count),
    K.shift_xor(64n,29n,I.raw(64n,K.first(),K.second(),K.prime(),S.bits64(x),S.bits64(y),S.bits64(z))),
    I.triple(64n,K.first(),K.second(),K.prime(),29n,S.bits64(x),S.bits64(y),S.bits64(z)),
    S.bits64(count),{==},
    I.three(64n,K.first(),K.second(),K.prime(),29n,S.bits64(x),S.bits64(y),S.bits64(z)),ok)

def Safety.total(x,y,z,count,ok):
  +x = x
  +y = y
  +z = z
  +count = count
  I.witness(Model.run(x,y,z,count),64n,
    I.triple(64n,K.first(),K.second(),K.prime(),29n,S.bits64(x),S.bits64(y),S.bits64(z)),S.bits64(count),
    L.bucket(x,y,z,count,ok))

def Safety.satisfiable():
  (0n,(0n,(0n,(1n,{==}))))
