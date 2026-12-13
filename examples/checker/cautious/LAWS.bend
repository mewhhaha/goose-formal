import Base
import ./Model.bend as Model

def expected(+i: Nat) -> Bool:
  Bool.not(Bool.or(Nat.is_eq(i, 2n), Nat.is_eq(i, 6n)))

law cautious_answers:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
