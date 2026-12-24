import Base
import ./Capture.bend as C
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionCache.bend as W
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U

# The answer and the returned program both follow the frame rule, for
# every input. Inputs that make the source fail make the rule fail too.
law frame:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}

# A negative or out-of-range type has an empty frame.
law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == W.value(xs,W.Width{0n,ys}) : S.Value}

# A cached frame is returned as it is, even when it is stale.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for hit: {F.hit(ys,S.bits64(id)) == True{} : Bool}
  {M.run(xs,ys,id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),ys}) : S.Value}

# An accepted call answers, and the magnitude of the frame is at most the
# weight that the entry condition computes for the type.
law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  E.Output(xs,E.bound(xs,ys,S.bits64(id)),M.run(xs,ys,id))
