import Base
import ./Semantics.bend as S
import ./QueryUpdate.bend as E
import ./Safety.bend as Safety

def Safety.calls(xs,i,j,v,b,ok):
  +xs = xs
  +i = i
  +j = j
  +v = v
  +b = b
  +sim = E.machine(xs,i,j,v,b,Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs)))
  Equal.trans(S.Value,E.source(True{},xs,i,j,v,b),sim,E.source(False{},xs,i,j,v,b),
    E.agreement(True{},xs,i,j,v,b),
    Equal.sym(S.Value,E.source(False{},xs,i,j,v,b),sim,E.agreement(False{},xs,i,j,v,b)))
