import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# Compare the actual byte lists, including an empty literal for an
# invalid ID. A malformed span on an existing row yields None.
law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +text: List<&2,Nat>
  {Model.run(data,rows,id,text) == S.predicate(X.same(data,rows,id,text)) : Maybe<&2,Bool>}
