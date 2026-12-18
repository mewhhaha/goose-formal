import Base
import ./QueryUpdate.bend as E
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Token.bend as T
import ./Safety.bend as Safety

def L.result(xs,i,j,v,b,ok):
  +xs = xs
  +i = i
  +j = j
  +v = v
  +b = b
  +l = Nat.cmp(i,S.rows(xs))
  +r = Nat.cmp(j,S.rows(xs))
  Equal.trans(S.Value,E.source(False{},xs,i,j,v,b),E.machine(xs,i,j,v,b,l,r),S.Good{E.after(xs,i,j,v,b)},
    E.agreement(False{},xs,i,j,v,b),E.success(xs,i,j,v,b,l,r,T.yes(E.entry(b,l,r),ok)))

def Safety.total(xs,i,j,v,b,ok):
  +xs = xs
  +i = i
  +j = j
  +v = v
  +b = b
  (E.after(xs,i,j,v,b),L.result(xs,i,j,v,b,ok))

def Safety.satisfiable():
  ([[0n]],(1n,(0n,(1n,(False{},{==})))))
