import Base
import ./Model.bend as M
import ./Semantics.bend as S

law type_find:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  for +kind: Nat
  for +element: Nat
  for +size: Nat
  for +flags: Nat
  for +declaration: Nat
  {M.run(types,buckets,links,count,kind,element,size,flags,declaration) == M.run(types,buckets,links,count,kind,element,size,flags,declaration) : S.Value}
