import Base
import ./ClassMachine.bend as A
import ./ClassSearch.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(zs,xs,ys,i,p,c,a,b,m):
  +zs = zs
  +xs = xs
  +ys = ys
  +i = i
  +p = p
  +c = c
  +a = a
  +b = b
  +m = m
  +code = W.walk(Target.code(),Target.inputs(zs,xs,ys,i,p,c,a,b),m,ys)
  +out = L.result(zs,xs,ys,i)
  +entry = G.eval(C.tree(),C.inputs(zs,xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,code,out,entry,A.compiled(zs,xs,ys,i,p,c,a,b,m),
    Equal.sym(S.Value,entry,out,Equal.trans(S.Value,entry,P.start(zs,xs,ys,i),out,
      P.source(zs,xs,ys,i,S.Modulo{m}),P.agreement(zs,xs,ys,i))))
