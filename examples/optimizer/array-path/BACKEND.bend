import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./ArrayPath.bend as K
import ./ArrayPathMachine.bend as Machine
import ./ArrayPathTranslation.bend as N

def T.execution(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m):
  +xs = xs
  +ys = ys
  +zs = zs
  +fs = fs
  +a = a
  +b = b
  +c = c
  +i = i
  +p = p
  +q = q
  +r = r
  +d0 = d0
  +h0 = h0
  +d1 = d1
  +h1 = h1
  +d2 = d2
  +h2 = h2
  +d3 = d3
  +m = m
  +code = W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs)
  +out = K.result(xs,ys,zs,fs,b,c,i)
  +goal = G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Modulo{m})
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,ys,zs,fs,a,b,c,i,Machine.Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3},m),
    Equal.sym(S.Value,goal,out,N.source(xs,ys,zs,fs,a,b,c,i,S.Modulo{m})))
