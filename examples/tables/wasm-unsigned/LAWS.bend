import Base
import ./Model.bend as Model
import ./UnsignedQuery.bend as U

law unsigned:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{U.answer(xs,id)} : Maybe<&2,Bool>}
