import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./HeapSpec.bend as L
import ./Wasm.bend as W
import ./Target.bend as T
import ./NestFrame.bend as H
import ./NestModel.bend as N
import ./HeapAnswer.bend as Source
import ./HeapWasm.bend as X

def T.execution(xs,i,x,d,p,a,h,m):
  +xs = xs
  +i = i
  +x = x
  +d = d
  +p = p
  +a = a
  +h = h
  +m = m
  +n = S.paced(S.rows(xs),26n)
  +ls : W.Locals = T.inputs(xs,i,x,d,p,a,h)
  +out = N.value(L.result(S.Modulo{m},xs,i,x,d))
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i,x,d),S.Modulo{m}),out,Source.source(xs,i,x,d,S.Modulo{m})) :
    {W.nested_calls(T.code(),ls,m,T.recursion(),4n,26n,xs) == _ : S.Value}
  X.observed(W.nested_exec(X.code(n,1n+S.rows(xs)),H.run(ls),m),L.result(S.Modulo{m},xs,i,x,d),
    X.answers(n,0n,1n+S.rows(xs),H.Memory{p,a,h,W.Unknown{}},xs,S.bits64(i),S.bits64(x),S.bits64(d),True{},W.BaseLocals{},X.blank(),0n,m))
