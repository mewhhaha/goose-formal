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
  %Equal.sym(S.Value,R.again(i,R.program(xs,ys,i)),R.post(a,b,R.value(xs,i,1n),R.copied(xs,ys,i)),R.read_form(xs,ys,i)) :
    {Q.load(1n,a,Q.load(1n,b,Q.load(1n,a,S.Good{R.result(xs,ys,i)}))) == _ : S.Value}
  R.read_machine(a,b,R.value(xs,i,1n),R.copied(xs,ys,i))
