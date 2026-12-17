import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./OperandDecision.bend as D
import ./OperandMachine.bend as M
import ./OperandSafety.bend as Safe
import ./OperandSource.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def T.execution(xs,ys,a,t,b,p,d,h,u,v,m):
  +xs = xs
  +ys = ys
  +a = a
  +t = t
  +b = b
  +p = p
  +d = d
  +h = h
  +u = u
  +v = v
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,a,t,b),S.Modulo{m}),D.result(L.array(),xs,ys,a,t,b),
    P.answer(xs,ys,a,t,b,S.Modulo{m},Safe.modulo(L.array(),xs,a,P.actual(L.array(),xs,b),m))) :
    {W.walk(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,ys) == _ : S.Value}
  M.answer(xs,ys,a,t,b,p,d,h,u,v,m)
