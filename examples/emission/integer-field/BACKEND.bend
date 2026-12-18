import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./SignedAddress.bend as A
import ./SignedConstMachine.bend as M
import ./Target.bend as Target
import ./Wasm.bend as W

def matched(+xs: List<&2,Nat>,+w: Nat,+x: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.field_result(Target.code(),Target.inputs(xs,w,x,r,p,h),m) ==
   S.choose(S.bit(Nat.is_ne(w,126n)),M.paths32(xs,x),M.paths64(xs,x)) : S.Value}:
  {==}

def paths(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+x: Nat) ->
  {S.choose(S.bit(Nat.is_ne(a,b)),M.paths32(xs,x),M.paths64(xs,x)) ==
   S.Good{S.Buffer{xs,A.bytes(x,Nat.is_eq(a,b))}} : S.Value}:
  match a b:
    case 0n 0n: M.emitted64(xs,x)
    case 0n 1n+j: M.emitted32(xs,x)
    case 1n+i 0n: M.emitted32(xs,x)
    case 1n+i 1n+j: paths(xs,i,j,x)

def program(+xs: List<&2,Nat>,+w: Nat,+x: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.field_result(Target.code(),Target.inputs(xs,w,x,r,p,h),m) ==
   S.Good{S.Buffer{xs,A.bytes(x,Nat.is_eq(w,126n))}} : S.Value}:
  Equal.trans(S.Value,W.field_result(Target.code(),Target.inputs(xs,w,x,r,p,h),m),
    S.choose(S.bit(Nat.is_ne(w,126n)),M.paths32(xs,x),M.paths64(xs,x)),
    S.Good{S.Buffer{xs,A.bytes(x,Nat.is_eq(w,126n))}},
    matched(xs,w,x,r,p,h,m),paths(xs,w,126n,x))

def space() -> {W.reservation(Target.code()) == 56n : Nat}:
  {==}

def checked(+code: W.Code,+ls: W.Locals,+m: Nat,room: {W.reservation(code) == 56n : Nat}) ->
  {W.field_const(code,ls,m) == W.field_result(code,ls,m) : S.Value}:
  +v = W.field_result(code,ls,m)
  %Equal.sym(Nat,W.reservation(code),56n,room) :
    {Bool.pick(S.Value,Nat.is_le(56n,_),v,S.Fault{}) == v : S.Value}
  {==}

def Target.execution(xs,w,x,r,p,h,m):
  +xs = xs
  +x = x
  +w = w
  +r = r
  +p = p
  +h = h
  +m = m
  +goal : S.Atom = S.Buffer{xs,A.bytes(x,Nat.is_eq(w,126n))}
  +env = C.inputs(xs,w,x)
  +model = G.eval(C.tree(),env,S.Modulo{m})
  +ls = Target.inputs(xs,w,x,r,p,h)
  +code = Target.code()
  %Equal.sym(S.Value,W.field_const(code,ls,m),W.field_result(code,ls,m),
    checked(code,ls,m,space())) : {_ == model : S.Value}
  Equal.trans(S.Value,W.field_result(code,ls,m),S.Good{goal},model,
    program(xs,w,x,r,p,h,m),
    Equal.sym(S.Value,model,S.Good{goal},R.returned(C.tree(),env,m,goal,L.emit(xs,w,x))))
