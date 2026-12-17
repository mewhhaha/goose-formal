import Base
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TableRoles.bend as R

def Safety.calls(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +write = R.program(xs,ys,i)
  +bounds = R.valid(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)))
  %Equal.sym(S.Value,bounds,S.bit(True{}),ok) :
    {R.again(i,S.choose(_,write,S.Fault{})) == R.again(i,write) : S.Value}
  {==}
