import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.write(xs,id,v,ok):
  +xs = xs
  +id = id
  V.write(0n,xs,id,0n,v,V.bound(Nat.is_lt(id,S.rows(xs)),ok))

def Safety.total(xs,id,v,ok):
  +xs = xs
  +id = id
  +v = v
  (V.owner(0n,S.replaced(xs,id,0n,v)),L.write(xs,id,v,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,{==})))
