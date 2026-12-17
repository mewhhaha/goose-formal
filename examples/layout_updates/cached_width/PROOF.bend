import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.cache(xs,id,a,b,ok):
  +xs = xs
  +id = id
  C.lookup_ok(xs,id,a,b,V.bound(C.enabled(xs,id),ok))

def Safety.total(xs,id,a,b,ok):
  +xs = xs
  +id = id
  +a = a
  +b = b
  (C.result(xs,id,a,b),L.cache(xs,id,a,b,ok))

def Safety.satisfiable():
  ([[]],(0n,(True{},(False{},{==}))))
