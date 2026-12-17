import Base
import ./DeclMachine.bend as A
import ./DeclSource.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,i,p,a,b,m):
  +xs = xs
  +i = i
  +p = p
  +a = a
  +b = b
  +m = m
  +code = W.walk(Target.code(),Target.inputs(xs,i,p,a,b),m,xs)
  +out = L.result(xs,i)
  +entry = G.eval(C.tree(),C.inputs(xs,i),S.Modulo{m})
  Equal.trans(S.Value,code,out,entry,A.compiled(xs,i,p,a,b,m),
    Equal.sym(S.Value,entry,out,Equal.trans(S.Value,entry,P.start(xs,i),out,
      P.source(xs,i,S.Modulo{m}),P.agreement(xs,i))))
