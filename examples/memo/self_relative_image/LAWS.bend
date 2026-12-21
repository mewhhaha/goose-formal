import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Model.bend as M
import ./GuardRule.bend as R
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as D

# Includes all cache writes, propagated child changes and faults.
law guarded:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

# Invalid signed keys return false without changing the table.
law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

# A hit leaves the receiver unchanged, even for a stale value.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +c: D.Class
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool}
  for hit: {R.lookup(ys,S.bits64(id)) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys}) : S.Value}

# The guard's successful class-1 result supplies the table scanned and
# written. This includes an early break which publishes a false answer.
law published:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +zs: List<&2,List<&2,Nat>>
  for +b: Bool
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for +valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool}
  for miss: {R.lookup(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>}
  for tag: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool}
  for +guard: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Sized{D.Class1{},zs} : D.Reply}
  for done: {R.scan(xs,zs,S.bits64(id)) == Some{b} : Maybe<&2,Bool>}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{b,R.changed(zs,S.bits64(id),b)}) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
