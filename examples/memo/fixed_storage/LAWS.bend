import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageRule.bend as R

# The answer and the returned program both follow the storage rule, for
# every input. Inputs that make the source fail make the rule fail too.
law storage:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,id) : S.Value}

# A negative or out-of-range type has fixed storage.
law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(id,ys) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{True{},ys}) : S.Value}

# A cached code is returned as it is, even when it is stale.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +c: D.Class
  for inside: {X.outside(id,ys) == False{} : Bool}
  for narrow: {D.valid_key(S.Exact{},id) == True{} : Bool}
  for hit: {R.lookup(ys,id) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys}) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
