import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./QueryEffect.bend as E
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.update(xs,i,v,b,ok):
  D.live(xs,i,v,S.Bit{b},ok)

def Safety.total(xs,i,v,b,ok):
  +xs = xs
  +i = i
  +v = v
  +b = b
  (S.Pair{S.Bit{b},E.record(S.replaced(xs,i,0n,v))},L.update(xs,i,v,b,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(0n,(True{},{==}))))
