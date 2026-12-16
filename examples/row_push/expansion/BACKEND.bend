import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./PROOF.bend as P
import ./LAWS.bend as L
import ./Goose.bend as G
import ./Capture.bend as C

def Target.execution(xs,v,ty,t,record,data0,header0,m):
  +xs = xs
  +v = v
  +ty = ty
  +t = t
  +m = m
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,v,ty,t),S.Modulo{m}),S.Good{L.answer(xs,v,ty,t)},
    P.compute(xs,v,ty,t,S.Modulo{m},{==},{==},{==},{==}))
