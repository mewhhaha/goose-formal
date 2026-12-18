import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./ScalarImportSource.bend as N
import ./ScalarImportMachine.bend as Machine

def T.execution(xs,ys,i,p,a,h,b,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +p = p
  +a = a
  +h = h
  +b = b
  +g = g
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  +out = L.result(xs,ys,i)
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,ys,i,p,a,h,b,g,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,N.entry(xs,ys,i),out,
      N.source(xs,ys,i,S.Modulo{m}),N.agreement(xs,ys,i))))
