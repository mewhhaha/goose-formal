import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Safety.bend as Safety

def Safety.calls(xs,ys,i,active,ok):
  match active:
    case True{}: R.required(False{},R.pre(xs,ys,i),i,R.program(xs,ys,i),ok)
    case False{}: {==}
