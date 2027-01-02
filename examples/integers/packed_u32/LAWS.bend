import Base
import ./Model.bend as Model

# Wrapping 2^32 + 4 to i32 leaves the value 4. Its checked conversion
# to u32 succeeds for every input to the comparison.
law value:
  for +a: Nat
  {Model.run(a) == Some{Nat.is_eq(a,4n)} : Maybe<&2,Bool>}
