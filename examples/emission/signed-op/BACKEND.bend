import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./SignedOp.bend as O
import ./SignedOpMachine.bend as M
import ./Target.bend as Target
import ./Wasm.bend as W

def matched(+xs: List<&2,Nat>,+op: Nat,+x: Nat,+ptr: Nat,+m: Nat) ->
  {W.signed_op(Target.code(),Target.inputs(xs,op,x,ptr),m) == M.paths(xs,op,x) : S.Value}:
  {==}

def Target.execution(xs,op,x,ptr,m):
  +xs = xs
  +op = op
  +x = x
  +m = m
  +ptr = ptr
  +goal : S.Atom = S.Buffer{xs,op <> O.bytes(x)}
  +env = C.inputs(xs,op,x)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  %Equal.sym(S.Value,W.signed_op(Target.code(),Target.inputs(xs,op,x,ptr),m),
     M.paths(xs,op,x),matched(xs,op,x,ptr,m)) : {_ == model : S.Value}
  Equal.trans(S.Value,M.paths(xs,op,x),S.Good{goal},model,M.emitted(xs,op,x),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,op,x))))
