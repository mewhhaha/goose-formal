import Base
import ./Model.bend as Model

# Narrowing the low word of 2^32 + 4 succeeds before the comparison.
law value:
  for +a: Nat
  {Model.run(a) == Some{Nat.is_eq(a,4n)} : Maybe<&2,Bool>}
