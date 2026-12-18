import Base
import ./Semantics.bend as S
import ./QueryUpdate.bend as E
import ./Target.bend as Target

def Target.execution(xs,i,j,v,b,record,data,header,m):
  match b:
    case True{}:
      +xs = xs
      +i = i
      +j = j
      +v = v
      Equal.sym(S.Value,E.source(False{},xs,i,j,v,True{}),
        E.machine(xs,i,j,v,True{},Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))),E.agreement(False{},xs,i,j,v,True{}))
    case False{}:
      +xs = xs
      +i = i
      +j = j
      +v = v
      Equal.sym(S.Value,E.source(False{},xs,i,j,v,False{}),
        E.machine(xs,i,j,v,False{},Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))),E.agreement(False{},xs,i,j,v,False{}))
