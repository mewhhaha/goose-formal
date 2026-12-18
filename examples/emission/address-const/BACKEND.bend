import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./SignedAddress.bend as A
import ./SignedAddressMachine.bend as U
import ./SignedConstMachine.bend as M
import ./Target.bend as Target
import ./Wasm.bend as W

def matched(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m) == U.paths(xs,x,wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def program(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m) ==
   S.Good{S.Buffer{xs,A.bytes(x,wide)}} : S.Value}:
  Equal.trans(S.Value,W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m),
    U.paths(xs,x,wide),S.Good{S.Buffer{xs,A.bytes(x,wide)}},
    matched(xs,x,wide,ptr,m),U.emitted(xs,x,wide))

def space() -> {W.reservation(Target.code()) == 56n : Nat}:
  {==}

def Target.execution(xs,x,wide,ptr,m):
  +xs = xs
  +x = x
  +wide = wide
  +ptr = ptr
  +m = m
  +goal : S.Atom = S.Buffer{xs,A.bytes(x,wide)}
  +env = C.inputs(xs,x,wide)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  +ls = Target.inputs(xs,x,wide,ptr)
  +code = Target.code()
  %Equal.sym(S.Value,W.signed_const(code,ls,m),W.constant_result(code,ls,m),
    M.checked(code,ls,m,space())) : {_ == model : S.Value}
  Equal.trans(S.Value,W.constant_result(code,ls,m),S.Good{goal},model,
    program(xs,x,wide,ptr,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,x,wide))))
