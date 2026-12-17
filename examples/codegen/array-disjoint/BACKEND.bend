import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Capture.bend as C
import ./Target.bend as Target
import ./ArrayDecision.bend as D
import ./ArrayResult.bend as A
import ./PROOF.bend as P

def original(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,i,j,w),S.Modulo{m}) == S.bit(D.answer(xs,i,j,w)) : S.Value}:
  P.source(xs,i,j,w)

def Target.execution(xs,i,j,w,r,d,h,m):
  +xs = xs
  +i = i
  +j = j
  +w = w
  +r = r
  +d = d
  +h = h
  +m = m
  +out = S.bit(D.answer(xs,i,j,w))
  +model = G.eval(C.tree(),C.inputs(xs,i,j,w),S.Modulo{m})
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(xs,i,j,w,r,d,h),m),out,model,
    A.compiled(xs,i,j,w,r,d,h,m),Equal.sym(S.Value,model,out,original(xs,i,j,w,m)))
