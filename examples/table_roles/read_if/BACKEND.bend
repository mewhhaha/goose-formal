import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Target.bend as Target

def Target.execution(xs,ys,i,active,record,d0,h0,d1,h1,m):
  match active:
    case True{}: R.lowered(xs,ys,i)
    case False{}: {==}
