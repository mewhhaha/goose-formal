import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./TableWalks.bend as A
import ./TableWalksMachine.bend as Machine
import ./TableWalksSource.bend as P

def T.execution(xs,ys,i,p,q,d,e,m):
  +xs = xs
  +ys = ys
  +i = i
  +p = p
  +q = q
  +d = d
  +e = e
  +m = m
  +code = W.walk_tables(T.code(),T.inputs(xs,ys,i,p,q,d,e),m)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,code,A.result(xs,ys,i),goal,Machine.compiled(xs,ys,i,p,q,d,e,m),
    Equal.sym(S.Value,goal,A.result(xs,ys,i),P.source(xs,ys,i,S.Modulo{m})))
