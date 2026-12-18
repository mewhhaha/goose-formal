import Base
import ./Semantics.bend as S
import ./QueryEffect.bend as E
import ./Target.bend as Target

def Target.execution(xs,i,j,b,record,data,header,m):
  match b:
    case True{}:
      +xs = xs
      +i = i
      +j = j
      Equal.sym(S.Value,E.source(xs,i,j,True{}),
        E.machine(xs,i,j,True{},Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))),E.agreement(xs,i,j,True{}))
    case False{}:
      +xs = xs
      +i = i
      +j = j
      Equal.sym(S.Value,E.source(xs,i,j,False{}),
        E.machine(xs,i,j,False{},Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))),E.agreement(xs,i,j,False{}))
