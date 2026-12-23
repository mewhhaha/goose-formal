import Base
import ./Bits.bend as B
import ./Model.bend as Model

# All 32 bits of -1 are ones.
law unset:
  for +x: Nat
  {Model.run(x) == Some{Bool.not(B.matches(B.ones(32n),x))} : Maybe<&2, Bool>}
