import Base
import ./Capture.bend as C
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameRule.bend as R
import ./FrameFresh.bend as Fresh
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

# Repeat the query on the returned program. Even a stale hit is stable.
law retry:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&w:Nat -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {M.run(xs,zs,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

# On an open array, clearing the whole memo word forces an actual
# recomputation of the image test and the frame, irrespective of old bits.
law cold_array:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for open: {Fresh.array(ys,S.bits64(id)) == True{} : Bool}
  {M.run(xs,Fresh.clear(ys,S.bits64(id)),id) == W.value(xs,W.Width{24n,Fresh.refreshed(ys,S.bits64(id))}) : S.Value}

# The row invariant is a layout fact, independent of the evaluator. Both
# executions return the stored frame. Only the cold one updates the table.
law fresh_array:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for +narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for open: {Fresh.array(ys,S.bits64(id)) == True{} : Bool}
  for hit: {F.hit(ys,S.bits64(id)) == True{} : Bool}
  for sound: {F.cached(ys,S.bits64(id)) == 24n : Nat}
  {M.run(xs,ys,id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),ys}) : S.Value} &
  {M.run(xs,Fresh.clear(ys,S.bits64(id)),id) ==
    W.value(xs,W.Width{F.cached(ys,S.bits64(id)),Fresh.refreshed(ys,S.bits64(id))}) : S.Value}
