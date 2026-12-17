import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./OperatorKey.bend as K
import ./OperatorMachine.bend as D
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Generalize the fallback values so the kernel need never expand the
# all-ones word as a unary natural. The zero instance is the quoted code.
def vary(code: W.Code, +t: Nat) -> W.Code:
  match code:
    case W.Step{W.Boundary64{True{},0n},tail}:
      W.Step{W.Boundary64{True{},t},vary(tail,t)}
    case W.Step{v,tail}:
      W.Step{v,vary(tail,t)}
    case W.Block{head,tail}:
      W.Block{vary(head,t),vary(tail,t)}
    case rest: rest

def original() -> {vary(Target.code(),0n) == Target.code() : W.Code}:
  {==}

def body(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +a: Nat, +b: Nat,
         r: Nat, d: Nat, h: Nat, m: Nat) ->
  {W.run(vary(Target.code(),t),Target.inputs(xs,op,a,b,r,d,h),m) == D.four(t,xs,op,a,b) : S.Value}:
  {==}

def captured(+xs: List<&2,List<&2,Nat>>, +op: Nat, +a: Nat, +b: Nat, m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,op,a,b),S.Modulo{m}) == K.program(0n,xs,op,a,b) : S.Value}:
  {==}

def Target.execution(xs,op,a,b,r,d,h,m):
  +xs = xs
  +op = op
  +a = a
  +b = b
  +r = r
  +d = d
  +h = h
  +m = m
  +ls = Target.inputs(xs,op,a,b,r,d,h)
  +out = G.eval(C.tree(),C.inputs(xs,op,a,b),S.Modulo{m})
  %original() : {W.run(_,ls,m) == out : S.Value}
  %Equal.sym(S.Value,W.run(vary(Target.code(),0n),ls,m),D.four(0n,xs,op,a,b),body(0n,xs,op,a,b,r,d,h,m)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,D.four(0n,xs,op,a,b),S.Good{K.result(0n,xs,op,a,b)},D.exact(0n,xs,op,a,b)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,out,K.program(0n,xs,op,a,b),captured(xs,op,a,b,m)) :
    {S.Good{K.result(0n,xs,op,a,b)} == _ : S.Value}
  Equal.sym(S.Value,K.program(0n,xs,op,a,b),S.Good{K.result(0n,xs,op,a,b)},K.correct(0n,xs,op,a,b))
