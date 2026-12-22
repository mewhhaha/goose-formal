import Base
import ./BitmapAgreement.bend as A
import ./BitmapModulo.bend as B
import ./BitmapWrap.bend as R
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def T.execution(xs,ys,after,p,a,b,m):
  +xs = xs
  +ys = ys
  +after = after
  +p = p
  +a = a
  +b = b
  +m = m
  +result = R.run(xs,ys,after)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,after),S.Modulo{m})
  Equal.trans(S.Value,W.walk(T.code(),T.inputs(xs,ys,after,p,a,b),m,ys),result,goal,
    A.agreement(xs,ys,after,p,a,b,m),Equal.sym(S.Value,goal,result,B.source(xs,ys,after,m)))
