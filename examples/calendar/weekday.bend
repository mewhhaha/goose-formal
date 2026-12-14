import Base
import ./Model.bend as Model

law monday_to_friday:
  for +day: Nat
  {Model.run(day) == Some{Bool.and(Nat.is_le(1n, day), Nat.is_lt(day, 6n))} : Maybe<&2, Bool>}
