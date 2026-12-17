import Base
import ./Capture.bend as C
import ./Target.bend as T
import ./Goose.bend as G
import ./Wasm.bend as W
import ./LinearSource.bend as P
import ./LinearMachine.bend as M
import ./LinearDecision.bend as D
import ./LAWS.bend as L
import ./Semantics.bend as S

def T.execution(xs,ys,zs,i,p,q,d,h,u,v,m):
  +xs = xs
  +ys = ys
  +zs = zs
  +i = i
  +p = p
  +q = q
  +d = d
  +h = h
  +u = u
  +v = v
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Modulo{m}),D.result(L.storage(),xs,ys,zs,i),
    P.answer(xs,ys,zs,i,S.Modulo{m})) :
    {W.walk(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,xs) == _ : S.Value}
  M.answer(xs,ys,zs,i,p,q,d,h,u,v,m)
