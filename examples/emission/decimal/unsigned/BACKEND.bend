import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalUnsigned.bend as Call
import ./DecimalWrite.bend as D
import ./DecimalCall.bend as Loop
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Both the source and the emitted body append the same decimal text.
def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +answer : S.Atom = S.Buffer{xs,D.text(B.low(64n,x))}
  +source = G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m})
  +target = W.run(Target.code(),Target.inputs(xs,x,ptr),m)
  Equal.trans(S.Value,target,S.Good{answer},source,
    Loop.started(Target.code(),Target.writer0(),Target.inputs(xs,x,ptr),Loop.frame(xs,x,ptr),m,S.Good{answer},
      {==},{==},Call.correct(xs,x,ptr,m)),
    Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,x),m,answer,L.emit(xs,x))))
