import Base
import ./Model.bend as Model
import ./ArrayDecision.bend as D

law disjoint:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +w: Bool
  {Model.run(xs,i,j,w) == Some{D.answer(xs,i,j,w)} : Maybe<&2,Bool>}
