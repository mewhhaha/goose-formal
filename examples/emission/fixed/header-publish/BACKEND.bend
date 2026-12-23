import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MachineTrace.bend as T
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def matched(+xs: List<&2,Nat>,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {W.fixed_writer(Target.code(),Target.inputs(xs,wide,ptr),m) == S.Good{S.Buffer{xs,L.bytes(wide)}} : S.Value}:
  match wide:
    case False{}: T.narrow(xs,ptr,m)
    case True{}: T.wide(xs,ptr,m)

def Target.execution(xs,wide,ptr,m):
  +xs = xs
  +wide = wide
  +ptr = ptr
  +m = m
  +goal : S.Atom = S.Buffer{xs,L.bytes(wide)}
  +model = G.eval(C.tree(),C.inputs(xs,wide),S.Modulo{m})
  Equal.trans(S.Value,W.fixed_writer(Target.code(),Target.inputs(xs,wide,ptr),m),S.Good{goal},model,
    matched(xs,wide,ptr,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),C.inputs(xs,wide),m,goal,User.capture(xs,wide))))
