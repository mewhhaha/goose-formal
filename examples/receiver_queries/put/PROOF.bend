import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./QueryEffect.bend as E
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.update(xs,i,v,ok):
  D.total(xs,i,v,ok)

def Safety.total(xs,i,v,ok):
  +xs = xs
  +i = i
  +v = v
  (E.record(S.replaced(xs,i,0n,v)),L.update(xs,i,v,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(0n,{==})))
