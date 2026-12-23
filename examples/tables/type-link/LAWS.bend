import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law type_link:
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(buckets,links,id) == S.Fault{} : S.Value}
