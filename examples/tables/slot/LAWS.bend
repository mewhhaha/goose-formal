import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./Model.bend as Model

# The scalar check excludes stored and indexed integers. Among the
# remaining scalars, slots accept bool, float, and 32- or 64-bit int.
def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +row = S.row_at(xs,id)
  Bool.and(U.result(xs,id,U.scalar(row)),U.result(xs,id,U.slot(row)))

law scalar_slot:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
