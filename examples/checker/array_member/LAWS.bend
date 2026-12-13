import Base
import ./Model.bend as Model

def expected(+i: Nat) -> Bool:
  Bool.or(Bool.or(Nat.is_eq(i, 2n), Bool.or(Nat.is_eq(i, 16n), Nat.is_eq(i, 17n))),
    Bool.and(Nat.is_ge(i, 23n), Nat.is_le(i, 40n)))

law array_members:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
