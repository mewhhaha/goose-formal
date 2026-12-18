import Base
import ./QueryEffect.bend as E
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Token.bend as T
import ./Safety.bend as Safety

def L.result(xs,i,j,b,ok):
  +xs = xs
  +i = i
  +j = j
  +b = b
  +l = Nat.cmp(i,S.rows(xs))
  +r = Nat.cmp(j,S.rows(xs))
  Equal.trans(S.Value,E.source(xs,i,j,b),E.machine(xs,i,j,b,l,r),S.Good{E.after(xs,i,j,b)},
    E.agreement(xs,i,j,b),E.success(xs,i,j,b,l,r,T.yes(E.entry(b,l,r),ok)))

def Safety.total(xs,i,j,b,ok):
  +xs = xs
  +i = i
  +j = j
  +b = b
  (E.after(xs,i,j,b),L.result(xs,i,j,b,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(1n,(True{},{==}))))
