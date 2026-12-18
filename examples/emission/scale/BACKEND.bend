import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Scale.bend as F
import ./SignedAddress.bend as A
import ./SignedAddressMachine.bend as U
import ./SignedConstMachine.bend as M
import ./LebWrite.bend as P
import ./Wasm.bend as W
import ./Target.bend as Target

def globals(wide: Bool) -> W.Locals:
  W.shared(Target.inputs(Nil{},0n,wide,0n,0n,0n))

def literal(xs: List<&2,Nat>,wide: Bool,h: Nat,m: Nat,v: Nat) -> S.Value:
  out : W.Slot = W.Output{h,xs,11n,W.Unknown{}}
  args : W.Locals = W.SetAt{1n,W.Wide{v},W.SetAt{0n,out,globals(wide)}}
  W.write_constant(Target.callee1898(),args,m)

def last(wide: Bool,h: Nat,m: Nat,shift: Bool) -> S.Value:
  out : W.Slot = W.Output{h,Nil{},1n,W.Unknown{}}
  op = Bool.pick(Nat,shift,116n,108n)
  args : W.Locals = W.SetAt{1n,W.Wide{op},W.SetAt{0n,out,globals(wide)}}
  W.run_with(Target.callee1899(),args,m,10n)

def action(+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,+v: Nat,+shift: Bool) -> S.Value:
  S.apply(~S.splice,literal(xs,wide,h,m,v),last(wide,h,m,shift))

def matched(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.field_sequence(Target.code(),Target.inputs(xs,x,wide,r,p,h),m) ==
   F.run(~action,True{},xs,wide,h,m,S.bits64(x)) : S.Value}:
  {==}

def operand(+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,+v: Nat) ->
  {literal(xs,wide,h,m,v) == U.paths(xs,v,wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def operator(+wide: Bool,+h: Nat,+m: Nat,+shift: Bool) ->
  {last(wide,h,m,shift) == F.result(Nil{},[F.opcode(shift,wide)]) : S.Value}:
  match wide shift:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def correct(+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,+v: Nat,+shift: Bool) ->
  {action(xs,wide,h,m,v,shift) == F.result(xs,F.pair(v,shift,wide)) : S.Value}:
  +a = literal(xs,wide,h,m,v)
  +b = last(wide,h,m,shift)
  +ds = A.bytes(v,wide)
  +op = F.opcode(shift,wide)
  +goal = F.result(xs,F.pair(v,shift,wide))
  %Equal.sym(S.Value,a,F.result(xs,ds),
    Equal.trans(S.Value,a,U.paths(xs,v,wide),F.result(xs,ds),
      operand(xs,wide,h,m,v),U.emitted(xs,v,wide))) :
    {S.apply(~S.splice,_,b) == goal : S.Value}
  %Equal.sym(S.Value,b,F.result(Nil{},[op]),operator(wide,h,m,shift)) :
    {S.apply(~S.splice,F.result(xs,ds),_) == goal : S.Value}
  %P.last(ds,op) : {F.result(xs,_) == goal : S.Value}
  {==}

def program(+xs: List<&2,Nat>,+x: Nat,+wide: Bool,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.field_sequence(Target.code(),Target.inputs(xs,x,wide,r,p,h),m) ==
   F.result(xs,F.bytes(S.bits64(x),wide)) : S.Value}:
  +v = S.bits64(x)
  Equal.trans(S.Value,W.field_sequence(Target.code(),Target.inputs(xs,x,wide,r,p,h),m),
    F.run(~action,True{},xs,wide,h,m,v),F.result(xs,F.bytes(v,wide)),
    matched(xs,x,wide,r,p,h,m),F.emitted(~action,~correct,True{},xs,wide,h,m,v))

def space() -> {W.reservation(Target.code()) == 56n : Nat}:
  {==}

def checked(+code: W.Code,+ls: W.Locals,+m: Nat,room: {W.reservation(code) == 56n : Nat}) ->
  {W.field_pairs(code,ls,m) == W.field_sequence(code,ls,m) : S.Value}:
  +v = W.field_sequence(code,ls,m)
  %Equal.sym(Nat,W.reservation(code),56n,room) :
    {Bool.pick(S.Value,Nat.is_le(56n,_),v,S.Fault{}) == v : S.Value}
  {==}

def Target.execution(xs,x,wide,r,p,h,m):
  +xs = xs
  +x = x
  +wide = wide
  +r = r
  +p = p
  +h = h
  +m = m
  +goal : S.Atom = S.Buffer{xs,F.bytes(S.bits64(x),wide)}
  +env = C.inputs(xs,x,wide)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  +ls = Target.inputs(xs,x,wide,r,p,h)
  +code = Target.code()
  %Equal.sym(S.Value,W.field_pairs(code,ls,m),W.field_sequence(code,ls,m),
    checked(code,ls,m,space())) : {_ == model : S.Value}
  Equal.trans(S.Value,W.field_sequence(code,ls,m),S.Good{goal},model,
    program(xs,x,wide,r,p,h,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,x,wide))))
