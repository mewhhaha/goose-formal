import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as K
import ./Semantics.bend as S
import ./Model.bend as M
import ./ImageTypeRule.bend as X
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as F
import ./SizeClass.bend as D
import ./StorageRule.bend as R

# Includes faults and every memo write made by nested queries. The mode
# asks about any owner when false and about the value itself when true.
law relative:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +own: Bool
  {M.run(xs,ys,id,own) == Q.result(own,S.Exact{},xs,ys,id) : S.Value}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +own: Bool
  for out: {X.outside(id,ys) == True{} : Bool}
  {M.run(xs,ys,id,own) == S.Good{S.Pair{S.Bit{False{}},D.record(xs,ys)}} : S.Value}

# Each mode reads its own pair of memo bits and leaves the rows alone.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +own: Bool
  for +c: D.Class
  for inside: {X.outside(id,ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},id) == True{} : Bool}
  for hit: {Q.lookup(own,ys,id) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id,own) == S.Good{S.Pair{S.Bit{Nat.is_eq(D.size(c),1n)},D.record(xs,ys)}} : S.Value}

# A miss searches the row and writes its answer to those bits.
law missed:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +own: Bool
  for inside: {X.outside(id,ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},id) == True{} : Bool}
  for miss: {Q.lookup(own,ys,id) == None{} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id,own) == X.value(xs,Q.commit(own,id,Q.choose(own,xs,ys,S.row_at(ys,id),
    F.child(S.schedule(S.rows(ys),1n+S.rows(xs)),own,S.Exact{},xs),
    F.scan(S.passes(1n+S.rows(xs),S.schedule(S.rows(ys),1n+S.rows(xs))),own,S.Exact{},xs)))) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +own: Bool
  for ok: {G.eval(K.entry(),C.inputs(xs,ys,id,own),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id,own) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
