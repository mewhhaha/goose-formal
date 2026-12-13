import Base
import ./Model.bend as Model

# ASCII decimal digits occupy the half-open interval [48, 58).
law decimal_digit:
  for +c: Nat
  {Model.run(c) == Some{Bool.and(Nat.is_le(48n, c), Nat.is_lt(c, 58n))} : Maybe<&2, Bool>}
