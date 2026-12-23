import Base
import ./Capture.bend as C
import ./FrameOwner.bend as M
import ./Goose.bend as G
import ./RecordImage.bend as X
import ./RecordImageRun.bend as E
import ./RecordImageSource.bend as O
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The compiled recursion and its source agree with one rule, for all tables
# and register contents. The rule asks the byte-record query with the
# machine's arithmetic.
def Target.execution(xs,ys,id,f,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +m = m
  +p : S.Policy = S.Modulo{m}
  Equal.trans(S.Value,
    W.recursive(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),Target.inputs(xs,ys,id,f,r,d,h,e,g),m,
      Target.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    X.run(M.Plain{p},xs,ys,S.bits64(id),f),G.eval(C.tree(),C.inputs(xs,ys,id,f),p),
    E.execution(xs,ys,id,f,r,d,h,e,g,m),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,id,f),p),X.run(M.Plain{p},xs,ys,S.bits64(id),f),O.unchecked(p,xs,ys,id,f)))
