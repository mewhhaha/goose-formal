import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./FrameForSource.bend as N
import ./FrameForMachine.bend as Machine

def T.execution(xs,ys,f,island,key,p,l,a,h,b,m):
  +xs = xs
  +ys = ys
  +f = f
  +island = island
  +key = key
  +p = p
  +l = l
  +a = a
  +h = h
  +b = b
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,ys,f,island,key,p,l,a,h,b),m,ys)
  +out = L.result(xs,ys,f,island,key)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,f,island,key),S.Modulo{m})
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,ys,f,island,key,p,l,a,h,b,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,M.run(xs,ys,f,island,key),out,
      N.source(xs,ys,f,island,key,S.Modulo{m}),N.agreement(xs,ys,f,island,key))))
