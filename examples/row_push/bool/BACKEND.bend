import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./Target.bend as Target

def Target.execution(xs,v,t,record,data0,header0,m):
  match v:
    case True{}:
      +xs = xs
      +t = t
      Equal.sym(S.Value,N.guarded(xs,True{},N.result(xs,N.empty(15n,t))),N.result(xs,N.literal(15n,t,1n)),
        N.branch(xs,True{},N.empty(15n,t)))
    case False{}: {==}
