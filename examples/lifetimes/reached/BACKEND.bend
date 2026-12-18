import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./ReachedSource.bend as N
import ./ReachedMachine.bend as Machine

def T.execution(xs,ys,i,slot,p,a,h,b,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +slot = slot
  +p = p
  +a = a
  +h = h
  +b = b
  +g = g
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,ys,i,slot,p,a,h,b,g),m,xs)
  +out = L.result(xs,ys,i,slot)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,i,slot),S.Modulo{m})
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,ys,i,slot,p,a,h,b,g,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,M.run(xs,ys,i,slot),out,
      N.source(xs,ys,i,slot,S.Modulo{m}),N.agreement(xs,ys,i,slot))))
