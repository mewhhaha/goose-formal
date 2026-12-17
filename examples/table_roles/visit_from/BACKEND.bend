import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Target.bend as T
import ./Visit.bend as V
import ./VisitMachine.bend as M
import ./VisitSource.bend as P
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
  +root = W.get(ls,0n)
  +record : S.Value = S.Good{V.owner(xs,ys)}
  +initial = M.start(i,ls)
  +n = S.rows(xs)
  +run = W.walk_framed(T.code(),ls,m,ys,1n,record,xs)
  +body = M.run(1n+n,n,xs,ys,root,i,i,initial,m)
  +result = V.result(xs,ys,i)
  +model = Model.run(xs,ys,i)
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,run,body,goose,M.enter(xs,ys,i,p,d,h,e,a,m),
    Equal.trans(S.Value,body,result,goose,M.simulate(n,1n+n,xs,ys,i,p,d,h,e,a,m,i,initial,{==}),
      Equal.trans(S.Value,result,model,goose,Equal.sym(S.Value,model,result,L.effect(xs,ys,i)),
        Equal.sym(S.Value,goose,model,P.source(xs,ys,i,S.Modulo{m})))))
