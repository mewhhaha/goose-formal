import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Safety.bend as Safety

def Safety.calls(xs,ys,i,skip,ok):
  match skip:
    case True{}: {==}
    case False{}: R.required(True{},R.pre(xs,ys,i),i,R.program(xs,ys,i),ok)
