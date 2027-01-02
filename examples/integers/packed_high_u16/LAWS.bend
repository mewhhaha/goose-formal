import Base
import ./Model.bend as Model
import ./Signed.bend as Z

# First discard the high word. The remaining 2^15 + 1 fits u16.
law value:
  for +a: Nat
  for +k: Nat
  for lower: {k == 14n : Nat}
  {Model.run(a) == Some{Nat.is_eq(a,1n+Z.weight(1n+k))} : Maybe<&2,Bool>}
