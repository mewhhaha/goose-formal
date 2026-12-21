import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlagField.bend as F
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as H
import ./Model.bend as M
import ./RegionCache.bend as K
import ./RegionRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# All exits, including failures, agree with the recursive rule.
law width:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == K.value(xs,K.Width{0n,ys}) : S.Value}

# A matching tag and bit 20 suffice, even for a stale cached width.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool}
  for hit: {K.hit(ys,S.bits64(id)) == True{} : Bool}
  {M.run(xs,ys,id) == K.value(xs,K.Width{K.cached(ys,S.bits64(id)),ys}) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&w:Nat -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

# On an admitted miss, zs is the table after image and child queries.
# Publication sets exactly bit 20 in the prepared flags. The low 32
# width bits sign-extend back to the returned answer.
law published:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for cold: {K.hit(ys,S.bits64(id)) == False{} : Bool}
  (&w:Nat -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == K.value(xs,K.Width{w,K.changed(zs,S.bits64(id),w)}) : S.Value} &
    {S.cell(S.row_at(K.changed(zs,S.bits64(id),w),S.bits64(id)),27n) == B.low(32n,w) : Nat} &
    {H.bits(K.changed(zs,S.bits64(id),w),S.bits64(id)) == B.value(F.marked(20n,11n,H.bits(K.prepared(zs,S.bits64(id)),S.bits64(id)))) : Nat} &
    {K.hit(K.changed(zs,S.bits64(id),w),S.bits64(id)) == True{} : Bool} &
    {K.cached(K.changed(zs,S.bits64(id),w),S.bits64(id)) == B.extend(31n,32n,B.low(32n,w)) : Nat} &
    {K.cached(K.changed(zs,S.bits64(id),w),S.bits64(id)) == w : Nat}))
