import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./Model.bend as Model

def scalar(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  U.result(xs,id,U.scalar(S.row_at(xs,id)))

# Scalars qualify directly. Fixed arrays qualify exactly when their
# element type is a scalar. Invalid type IDs never denote scalars.
def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +row = S.row_at(xs,id)
  Bool.or(scalar(xs,id),Bool.and(U.result(xs,id,U.fixed(row)),scalar(xs,S.cell(row,1n))))

law unforwarded:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
