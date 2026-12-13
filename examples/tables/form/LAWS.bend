import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./Model.bend as Model

# The C generator uses CC_REGISTER for relative references and
# integers with nonzero storage. Everything else uses CC_NATIVE.
def form(relative: Bool, stored: Bool) -> Nat:
  Bool.pick(Nat,Bool.or(relative,stored),1n,0n)

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  +row = S.row_at(xs,id)
  form(U.result(xs,id,U.relative(row)),U.result(xs,id,U.encoded(row)))

law value_form:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == S.word(answer(xs,id)) : S.Value}
