import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./NamespaceSource.bend as N
import ./NamespaceMachine.bend as Machine

def T.execution(ys,xs,i,p,a,h,b,g,m):
  +ys = ys
  +xs = xs
  +i = i
  +p = p
  +a = a
  +h = h
  +b = b
  +g = g
  +m = m
  +code = W.walk(T.code(),T.inputs(ys,xs,i,p,a,h,b,g),m,xs)
  +goal = G.eval(C.tree(),C.inputs(ys,xs,i),S.Modulo{m})
  +out = L.result(ys,xs,i)
  Equal.trans(S.Value,code,out,goal,Machine.compiled(ys,xs,i,p,a,h,b,g,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,M.run(ys,xs,i),out,
      N.source(ys,xs,i,S.Modulo{m}),N.agreement(ys,xs,i))))
