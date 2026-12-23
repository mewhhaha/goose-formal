import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkChain.bend as K
import ./MarkChainMachine.bend as M
import ./MarkChainSource.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./TableRoles.bend as R
import ./Wasm.bend as W

def T.execution(xs,ys,i,p,d,h,e,a,m):
  +xs = xs
  +ys = ys
  +i = i
  +p = p
  +d = d
  +h = h
  +e = e
  +a = a
  +m = m
  +ls = T.inputs(xs,ys,i,p,d,h,e,a)
  +n = S.rows(xs)
  +entry : W.Locals = W.SetAt{6n,W.Long{i},ls}
  +run = W.walk_framed(T.code(),ls,m,ys,1n,S.Good{R.owner(xs,ys)},xs)
  +body = M.run(1n+n,n,xs,ys,ys,M.tree(xs,ys,i,p,d,h,e,a),i,entry,m)
  +result = K.result(xs,ys,i)
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,run,body,goose,M.enter(xs,ys,i,p,d,h,e,a,m),
    Equal.trans(S.Value,body,result,goose,M.simulate(n,1n+n,xs,ys,ys,i,p,d,h,e,a,m,i,entry,{==},{==}),
      Equal.sym(S.Value,goose,result,P.source(xs,ys,i,S.Modulo{m}))))
