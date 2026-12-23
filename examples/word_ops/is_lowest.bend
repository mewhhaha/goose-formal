import Base
import ./Bits.bend as B
import ./Model.bend as Model

# The lowest i32 has only its sign bit set.
law lowest:
  for +x: Nat
  {Model.run(x) == Some{B.matches(B.zeros(31n,B.ones(1n)),x)} : Maybe<&2, Bool>}
