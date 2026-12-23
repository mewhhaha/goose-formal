import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Target.bend as T
import ./ResolveMachine.bend as R
import ./ResolveSource.bend as P
import ./ResolveSteps.bend as Steps

def T.execution(data,xs,ys,ts,ss,sym,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,m):
  +data = data
  +xs = xs
  +ys = ys
  +ts = ts
  +ss = ss
  +sym = sym
  +r = r
  +d0 = d0
  +h0 = h0
  +d1 = d1
  +h1 = h1
  +d2 = d2
  +h2 = h2
  +d3 = d3
  +h3 = h3
  +d4 = d4
  +h4 = h4
  +m = m
  +code = R.whole(R.Of{data,xs,ys,ts,ss},R.At{r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4},sym,m)
  +source = G.eval(C.tree(),C.inputs(data,xs,ys,ts,ss,sym),S.Modulo{m})
  Equal.trans(S.Value,code,L.result(data,xs,ys,ts,ss,sym),source,Steps.compiled(data,xs,ys,ts,ss,r,d0,h0,d1,h1,d2,h2,d3,h3,d4,h4,sym,m),
    Equal.sym(S.Value,source,L.result(data,xs,ys,ts,ss,sym),P.agreement(P.Source{False{},S.Modulo{m}},data,xs,ys,ts,ss,sym)))
