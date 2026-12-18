import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./SignedConstMachine.bend as M
import ./Target.bend as Target
import ./Wasm.bend as W

def matched(+xs: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat) ->
  {W.constant_result(Target.code(),Target.inputs(xs,x,ptr),m) == M.paths32(xs,x) : S.Value}:
  {==}

def space() -> {W.reservation(Target.code()) == 56n : Nat}:
  {==}

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +goal : S.Atom = S.Buffer{xs,65n <> K.bytes(B.extend(31n,32n,B.low(32n,x)))}
  +env = C.inputs(xs,x)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  +ls = Target.inputs(xs,x,ptr)
  +code = Target.code()
  %Equal.sym(S.Value,W.signed_const(code,ls,m),W.constant_result(code,ls,m),
    M.checked(code,ls,m,space())) : {_ == model : S.Value}
  %Equal.sym(S.Value,W.constant_result(code,ls,m),M.paths32(xs,x),
    matched(xs,x,ptr,m)) : {_ == model : S.Value}
  Equal.trans(S.Value,M.paths32(xs,x),S.Good{goal},model,M.emitted32(xs,x),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,x))))
