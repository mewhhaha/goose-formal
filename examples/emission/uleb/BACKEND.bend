import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Refine.bend as R
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Leb.bend as D
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as Target
import ./LebMachine.bend as H
import ./LebCall.bend as Call

def arguments(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat) ->
  {Target.inputs(xs,x,ptr) == H.arguments(ptr,xs,B.low(64n,x)) : W.Locals}:
  {==}

def root() -> {Call.code() == Target.code() : W.Code}:
  {==}

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +v : S.Atom = S.Buffer{xs,D.encode(10n,B.low(64n,x))}
  +source = G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m})
  %Equal.sym(W.Locals,Target.inputs(xs,x,ptr),H.arguments(ptr,xs,B.low(64n,x)),arguments(xs,x,ptr)) :
    {W.run(Target.code(),_,m) == source : S.Value}
  %root() : {W.run(_,H.arguments(ptr,xs,B.low(64n,x)),m) == source : S.Value}
  Equal.trans(S.Value,W.run(Call.code(),H.arguments(ptr,xs,B.low(64n,x)),m),S.Good{v},source,
    Call.correct(xs,x,ptr,m),
    Equal.sym(S.Value,source,S.Good{v},R.returned(C.tree(),C.inputs(xs,x),m,v,L.emit(xs,x))))
