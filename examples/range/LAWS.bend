import Base
import ./Model.bend as Model

# len is the byte count. at and size are the unsigned views of i64 inputs.
# The sum in this specification is mathematical and cannot overflow.
law range_exact:
  for len: Nat
  for at: Nat
  for size: Nat
  {Model.run(len, at, size) == Some{Nat.is_le(Nat.add(at, size), len)} : Maybe<&2, Bool>}
