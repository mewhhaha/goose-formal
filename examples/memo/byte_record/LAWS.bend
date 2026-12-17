import Base
import ./ByteClass.bend as D
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

# D.result specifies the returned bit and both tables. On a miss it
# excludes a root declaration and looks for a non-padding field with
# storage 1 or a relative type with length_storage 0.
law classifies:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,ys,id,frozen),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,id,frozen) == D.result(xs,ys,S.bits64(id),frozen) : S.Value}

def key(+i: Nat,ys: List<&2,List<&2,Nat>>) -> Bool:
  D.hit(D.cell(ys,i,23n),S.sum(64n,i,1n))

# The stored bit wins even if it is stale and the field links would
# fail the traversal contract. A hit makes no writes.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  for active: {D.skip(ys,S.bits64(id)) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for safe: {S.safe(S.Plus{},63n,S.bits64(id),1n) == True{} : Bool}
  for hit: {key(S.bits64(id),ys) == True{} : Bool}
  {Model.run(xs,ys,id,frozen) == S.Good{D.keep(xs,ys,D.saved(D.cell(ys,S.bits64(id),23n)))} : S.Value}
