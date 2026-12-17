import Base
import ./AltMachine.bend as A
import ./AltSearch.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,ys,i,p,a,b,m):
  +xs = xs
  +ys = ys
  +i = i
  +p = p
  +a = a
  +b = b
  +m = m
  +code = W.walk(Target.code(),Target.inputs(xs,ys,i,p,a,b),m,ys)
  +out = L.result(xs,ys,i)
  +entry = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,code,out,entry,A.compiled(xs,ys,i,p,a,b,m),
    Equal.sym(S.Value,entry,out,Equal.trans(S.Value,entry,P.start(xs,ys,i),out,
      P.source(xs,ys,i,S.Modulo{m}),P.agreement(xs,ys,i))))
