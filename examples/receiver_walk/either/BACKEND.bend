import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkTail.bend as K
import ./MarkTwice.bend as R
import ./MarkTwiceMachine.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def T.execution(xs,ys,i,j,r,d,h,e,a,m):
  +xs = xs
  +ys = ys
  +i = i
  +j = j
  +r = r
  +d = d
  +h = h
  +e = e
  +a = a
  +m = m
  +result = K.value(xs,R.result(xs,ys,i,j))
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Modulo{m})
  Equal.trans(S.Value,W.nested_queries(W.embedded(T.code(),T.leaves(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,j,r,d,h,e,a),m,
      T.queries(),ys,1n,S.Good{K.owner(xs,ys)},xs),
    result,goose,M.machine(xs,ys,i,j,r,d,h,e,a,m),Equal.sym(S.Value,goose,result,R.unchecked(S.Modulo{m},xs,ys,i,j)))
