import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.reread(xs,id,v,ok):
  +xs = xs
  +id = id
  V.reread(0n,xs,id,0n,v,V.bound(Nat.is_lt(id,S.rows(xs)),ok))

def Safety.total(xs,id,v,ok):
  +xs = xs
  +id = id
  +v = v
  (V.pair(0n,S.replaced(xs,id,0n,v),v),L.reread(xs,id,v,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,{==})))
