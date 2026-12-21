import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./GuardRule.bend as R
import ./GuardSource.bend as Source
import ./GuardScanWasm.bend as Program
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,ys,i,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +r = r
  +d = d
  +h = h
  +e = e
  +g = g
  +m = m
  +reply = R.result(S.Modulo{m},xs,ys,S.bits64(i))
  +actual = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    Target.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    reply,actual,Program.program(xs,ys,i,r,d,h,e,g,m),Equal.sym(S.Value,actual,reply,Source.source(S.Modulo{m},xs,ys,i)))
