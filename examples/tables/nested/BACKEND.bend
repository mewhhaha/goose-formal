import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./NestSpec.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./NestFrame.bend as H
import ./NestModel.bend as N
import ./NestAnswer.bend as Source
import ./NestWasm.bend as X

def T.execution(xs,i,x,d,p,a,h,m):
  +xs = xs
  +i = i
  +x = x
  +d = d
  +p = p
  +a = a
  +h = h
  +m = m
  +n = S.paced(S.rows(xs),130n)
  +ls : W.Locals = T.inputs(xs,i,x,d,p,a,h)
  +out = N.value(L.result(S.Modulo{m},xs,i,x,d))
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i,x,d),S.Modulo{m}),out,Source.source(xs,i,x,d,S.Modulo{m})) :
    {W.nested_calls(T.code(),ls,m,T.recursion(),4n,130n,xs) == _ : S.Value}
  X.observed(W.nested_exec(X.code(n,1n+S.rows(xs)),H.run(ls),m),L.result(S.Modulo{m},xs,i,x,d),
    X.calls(n,1n+S.rows(xs),H.Memory{p,a,h,W.Unknown{}},xs,S.bits64(i),S.bits64(x),S.bits64(d),True{},W.BaseLocals{},m))
