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

def globals(wide: Bool) -> W.Locals:
  W.shared(Target.inputs(Nil{},0n,wide,0n))

def literal(xs: List<&2,Nat>,v: Nat,wide: Bool,ptr: Nat,m: Nat) -> S.Value:
  out : W.Slot = W.Output{ptr,xs,11n,W.Unknown{}}
  args : W.Locals = W.SetAt{1n,W.Wide{v},W.SetAt{0n,out,globals(wide)}}
  W.write_constant(U.first(Target.code(),True{}),args,m)

def last(wide: Bool,ptr: Nat,m: Nat) -> S.Value:
  out : W.Slot = W.Output{ptr,Nil{},1n,W.Unknown{}}
  args : W.Locals = W.SetAt{1n,W.Wide{106n},W.SetAt{0n,out,globals(wide)}}
  W.run_with(U.first(Target.code(),False{}),args,m,10n)

def operand(+xs: List<&2,Nat>,+v: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {literal(xs,v,wide,ptr,m) == U.paths(xs,v,wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def operator(+wide: Bool,+ptr: Nat,+m: Nat) ->
  {last(wide,ptr,m) == S.Good{S.Buffer{Nil{},[A.opcode(wide)]}} : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def trace(+xs: List<&2,Nat>,+v: Nat,+wide: Bool,+ptr: Nat,+m: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_eq(v,0n)),S.buffer(xs),
    S.apply(~S.splice,literal(xs,v,wide,ptr,m),last(wide,ptr,m)))

def matched(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m) ==
   trace(xs,S.bits64(x),wide,ptr,m) : S.Value}:
  {==}

def joined(+xs: List<&2,Nat>,+v: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {trace(xs,v,wide,ptr,m) == S.Good{S.Buffer{xs,A.addition(v,wide)}} : S.Value}:
  +a = literal(xs,v,wide,ptr,m)
  U.combined(xs,v,wide,a,last(wide,ptr,m),
    Equal.trans(S.Value,a,U.paths(xs,v,wide),S.Good{S.Buffer{xs,A.bytes(v,wide)}},
      operand(xs,v,wide,ptr,m),U.emitted(xs,v,wide)),operator(wide,ptr,m))

def program(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+ptr: Nat,+m: Nat) ->
  {W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m) ==
   S.Good{S.Buffer{xs,A.addition(S.bits64(x),wide)}} : S.Value}:
  +v = S.bits64(x)
  Equal.trans(S.Value,W.constant_result(Target.code(),Target.inputs(xs,x,wide,ptr),m),
    trace(xs,v,wide,ptr,m),S.Good{S.Buffer{xs,A.addition(v,wide)}},
    matched(xs,x,wide,ptr,m),joined(xs,v,wide,ptr,m))

def space() -> {W.reservation(Target.code()) == 56n : Nat}:
  {==}

def Target.execution(xs,x,wide,ptr,m):
  +xs = xs
  +x = x
  +wide = wide
  +ptr = ptr
  +m = m
  +goal : S.Atom = S.Buffer{xs,A.addition(S.bits64(x),wide)}
  +env = C.inputs(xs,x,wide)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  +ls = Target.inputs(xs,x,wide,ptr)
  +code = Target.code()
  %Equal.sym(S.Value,W.signed_const(code,ls,m),W.constant_result(code,ls,m),
    M.checked(code,ls,m,space())) : {_ == model : S.Value}
  Equal.trans(S.Value,W.constant_result(code,ls,m),S.Good{goal},model,
    program(xs,x,wide,ptr,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,x,wide))))
