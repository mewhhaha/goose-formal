import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./FunctionCutoffSource.bend as N
import ./FunctionCutoffMachine.bend as Machine

def T.execution(xs,ys,i,owner,token,p,c,a,h,b,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +owner = owner
  +token = token
  +p = p
  +c = c
  +a = a
  +h = h
  +b = b
  +g = g
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,ys,i,owner,token,p,c,a,h,b,g),m,xs)
  +out = L.result(xs,ys,i,owner,token)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,i,owner,token),S.Modulo{m})
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,ys,i,owner,token,p,c,a,h,b,g,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,M.run(xs,ys,i,owner,token),out,
      N.source(xs,ys,i,owner,token,S.Modulo{m}),N.agreement(xs,ys,i,owner,token))))
