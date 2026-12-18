import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./StoragePathSource.bend as N
import ./StoragePathMachine.bend as Machine

def T.execution(xs,i,p,a,h,m):
  +xs = xs
  +i = i
  +p = p
  +a = a
  +h = h
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,i,p,a,h),m,xs)
  +goal = G.eval(C.tree(),C.inputs(xs,i),S.Modulo{m})
  +out = L.result(xs,i)
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,i,p,a,h,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,N.entry(xs,i),out,
      N.source(xs,i,S.Modulo{m}),N.agreement(xs,i))))
