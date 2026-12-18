import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./NSAliasSource.bend as P
import ./NSAliasMachine.bend as Machine

def T.execution(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f,m):
  +data = data
  +xs = xs
  +ys = ys
  +root = root
  +aliases = aliases
  +token = token
  +p = p
  +c = c
  +a = a
  +h = h
  +b = b
  +g = g
  +d = d
  +f = f
  +m = m
  +code = W.walk(T.code(),T.inputs(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f),m,ys)
  +out = L.result(data,xs,ys,root,aliases,token)
  +run = M.run(data,xs,ys,root,aliases,token)
  +goal = G.eval(C.tree(),C.inputs(data,xs,ys,root,aliases,token),S.Modulo{m})
  Equal.trans(S.Value,code,out,goal,Machine.compiled(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f,m),
    Equal.sym(S.Value,goal,out,Equal.trans(S.Value,goal,run,out,
      P.agrees(False{},data,xs,ys,root,aliases,token,S.Modulo{m}),P.agreement(data,xs,ys,root,aliases,token))))
