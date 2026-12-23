import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkTail.bend as K
import ./MarkTailMachine.bend as M
import ./MarkTailSource.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def T.execution(xs,ys,i,r,d,h,e,a,m):
  +xs = xs
  +ys = ys
  +i = i
  +r = r
  +d = d
  +h = h
  +e = e
  +a = a
  +m = m
  +result = K.value(xs,K.result(xs,ys,i))
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,a),m,T.recursion(),ys,1n,S.Good{K.owner(xs,ys)},xs),
    result,goose,M.machine(xs,ys,i,r,d,h,e,a,m),Equal.sym(S.Value,goose,result,P.source(False{},xs,ys,i,S.Modulo{m})))
