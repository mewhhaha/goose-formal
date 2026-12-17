import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.copied(xs,id,v,ok):
  +xs = xs
  +id = id
  V.post(False{},xs,id,0n,v,V.bound(Nat.is_lt(id,S.rows(xs)),ok))

def Safety.total(xs,id,v,ok):
  +xs = xs
  +id = id
  +v = v
  (V.result(False{},xs,id,0n,v),L.copied(xs,id,v,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,{==})))
