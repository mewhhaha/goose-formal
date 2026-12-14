import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.bucket(rows,x,y,ok):
  +x = x
  +y = y
  +rows = rows
  I.slot(Model.run(rows,x,y),
    K.shift_xor(64n,31n,K.initial(64n,K.first(),K.second(),S.bits64(x),S.bits64(y))),
    K.pair(64n,K.first(),K.second(),31n,S.bits64(x),S.bits64(y)),
    S.rows(rows),{==},
    K.two(64n,K.first(),K.second(),31n,S.bits64(x),S.bits64(y)),ok)

def Safety.total(rows,x,y,ok):
  +x = x
  +y = y
  +rows = rows
  I.witness(Model.run(rows,x,y),64n,
    K.pair(64n,K.first(),K.second(),31n,S.bits64(x),S.bits64(y)),S.rows(rows),
    L.bucket(rows,x,y,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(0n,{==})))
