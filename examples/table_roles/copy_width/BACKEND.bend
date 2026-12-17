import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Target.bend as Target
import ./Query.bend as Q

def Target.execution(xs,ys,i,record,d0,h0,d1,h1,m):
  +xs = xs
  +ys = ys
  +i = i
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  %Equal.sym(S.Value,R.program(xs,ys,i),R.outcome(a,b,R.copied(xs,ys,i)),R.copied_form(xs,ys,i)) :
    {S.update(Q.load(1n,a,Q.load(1n,b,S.table(R.changed(xs,ys,i)))),S.Good{R.owner(xs,ys)},1n) == _ : S.Value}
  R.copy_machine(a,b,xs,ys,R.changed(xs,ys,i))
