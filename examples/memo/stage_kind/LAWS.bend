import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M
import ./ImageTypeRule.bend as X
import ./RunRule.bend as R
import ./StageRule.bend as Rule
import ./SizeClass.bend as D

# Includes faults and the writes made by all three queries.
law stage:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == Rule.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == Rule.value(xs,Rule.Staged{0n,ys}) : S.Value}

# An array that is neither GROW nor GROWSHRINK, like any other kind,
# answers from cc_image_type and keeps the rows returned by that query.
law other:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for kind: {Rule.growing(S.row_at(ys,S.bits64(id))) == False{} : Bool}
  {M.run(xs,ys,id) == Rule.value(xs,Rule.imaged(X.run(S.Exact{},xs,ys,S.bits64(id)))) : S.Value}

# The size query runs only after a false self reply, on its rows.
law growing:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for kind: {Rule.growing(S.row_at(ys,S.bits64(id))) == True{} : Bool}
  {M.run(xs,ys,id) == Rule.value(xs,Rule.after(S.Exact{},xs,S.bits64(id),R.run(S.Exact{},xs,ys,S.bits64(id)))) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&n:Nat -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{n},D.record(xs,zs)}} : S.Value}))
