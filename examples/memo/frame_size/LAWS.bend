import Base
import ./Capture.bend as C
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameCold.bend as Cold
import ./FrameInvariant.bend as Inv
import ./FrameRule.bend as R
import ./FrameFresh.bend as Fresh
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as Memo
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

# All rows start with an empty C memo, even for nested queries.
# At an in-range i32 key the evaluator takes the missing-frame path.
law cold_start:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  Inv.Valid(xs,Cold.table(ys)) &
  {Memo.bits(Cold.table(ys),S.bits64(id)) == 0n : Nat} &
  {F.hit(Cold.table(ys),S.bits64(id)) == False{} : Bool} &
  {M.run(xs,Cold.table(ys),id) == W.value(xs,E.miss(xs,Cold.table(ys),S.bits64(id))) : S.Value}

# Include child writes as well as the final publication.
law preserves:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&w:Nat -> (&zs:U.Rows() ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {Cold.table(zs) == Cold.table(ys) : U.Rows()} & Cold.Preserved(ys,zs)))

# A hit established by an admitted cold computation agrees with a
# fresh run on its own output. No size is assumed for the cached row.
law fresh_published:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for ok: {G.eval(Q.entry(),C.inputs(xs,Cold.table(ys),id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&w:Nat -> (&zs:U.Rows() ->
    {M.run(xs,Cold.table(ys),id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {F.hit(zs,S.bits64(id)) == True{} : Bool} &
    {F.cached(zs,S.bits64(id)) == w : Nat} &
    {Inv.check(xs,ys,S.bits64(id),w) == True{} : Bool} &
    {M.run(xs,zs,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {M.run(xs,Cold.table(zs),id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

# Independently checked rows may be published in any order. An absent
# entry has no obligation. A hit must pass the fresh layout test.
law valid_update:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for +w: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for prior: Inv.Valid(xs,ys)
  for cert: {Inv.check(xs,ys,S.bits64(id),w) == True{} : Bool}
  {F.hit(F.changed(ys,S.bits64(id),w),S.bits64(id)) == True{} : Bool} &
  {F.cached(F.changed(ys,S.bits64(id),w),S.bits64(id)) == w : Nat} &
  {Cold.table(F.changed(ys,S.bits64(id),w)) == Cold.table(ys) : U.Rows()} &
  Inv.Valid(xs,F.changed(ys,S.bits64(id),w)) &
  {M.run(xs,F.changed(ys,S.bits64(id),w),id) == W.value(xs,W.Width{w,F.changed(ys,S.bits64(id),w)}) : S.Value}

law valid_exact:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for +w: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for hit: {F.hit(ys,S.bits64(id)) == True{} : Bool}
  for valid: Inv.Valid(xs,ys)
  for cert: {Inv.check(xs,ys,S.bits64(id),w) == True{} : Bool}
  {F.cached(ys,S.bits64(id)) == w : Nat} &
  {M.run(xs,ys,id) == W.value(xs,W.Width{w,ys}) : S.Value}

# A hit leaves the original receiver intact. The same key queried with
# all memos blank can write many rows, but returns the very same frame.
law fresh_valid:
  for +xs: U.Rows()
  for +ys: U.Rows()
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool}
  for hit: {F.hit(ys,S.bits64(id)) == True{} : Bool}
  for valid: Inv.Valid(xs,ys)
  (&zs:U.Rows() ->
    {M.run(xs,ys,id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),ys}) : S.Value} &
    {M.run(xs,Cold.table(ys),id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),zs}) : S.Value})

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
