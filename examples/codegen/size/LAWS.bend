import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeSize.bend as Y

law storage:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +wide: Bool
  {Model.run(xs,id,wide) == S.word(Y.answer(xs,id,wide)) : S.Value}
