import Base
import ./Capture.bend as C
import ./FixedWriter.bend as F
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MachineTrace.bend as T
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,ptr,m):
  +xs = xs
  +ptr = ptr
  +m = m
  +goal : S.Atom = S.Buffer{xs,F.flatten(L.narrow())}
  +model = G.eval(C.tree(),C.inputs(xs),S.Modulo{m})
  Equal.trans(S.Value,W.fixed_writer(Target.code(),Target.inputs(xs,ptr),m),S.Good{goal},model,
    T.narrow(xs,ptr,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),C.inputs(xs),m,goal,User.capture(xs))))
