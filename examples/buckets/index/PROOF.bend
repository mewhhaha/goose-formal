import Base
import ./BucketIndex.bend as I
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.bucket(rows,key,ok):
  I.direct(61n,S.bits64(key),S.rows(rows),ok)

def Safety.total(rows,key,ok):
  +rows = rows
  +key = key
  I.witness(Model.run(rows,key),64n,S.bits64(key),S.rows(rows),L.bucket(rows,key,ok))

def Safety.satisfiable():
  ([[0n]],(0n,{==}))
