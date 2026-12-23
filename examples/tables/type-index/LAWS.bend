import Base
import ./Model.bend as M
import ./Semantics.bend as S

law type_index_sync:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  {M.run(types,buckets,links,count) == M.run(types,buckets,links,count) : S.Value}
