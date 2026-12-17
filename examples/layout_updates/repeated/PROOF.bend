import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.second_hit(xs,id,pad,a,b,ok):
  C.twice(pad,False{},xs,id,a,b,ok)

def Safety.total(xs,id,pad,a,b,ok):
  +xs = xs
  +id = id
  +pad = pad
  +a = a
  +b = b
  (C.expected(xs,id,pad,a,b),L.second_hit(xs,id,pad,a,b,ok))

def Safety.satisfiable():
  ([[]],(0n,(False{},(True{},(False{},{==})))))
