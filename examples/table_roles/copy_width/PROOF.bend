import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def L.copy_width(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  %Equal.sym(S.Value,R.program(xs,ys,i),R.outcome(a,b,R.copied(xs,ys,i)),R.copied_form(xs,ys,i)) :
    {_ == S.Good{R.copied(xs,ys,i)} : S.Value}
  R.copy_checked(a,b,R.copied(xs,ys,i),T.yes(R.valid(a,b),ok))

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  (R.copied(xs,ys,i),L.copy_width(xs,ys,i,ok))

def Safety.satisfiable():
  ([[13n,2n]],([[7n,3n]],(0n,{==})))
