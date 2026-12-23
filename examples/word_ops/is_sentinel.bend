import Base
import ./Bits.bend as B
import ./Model.bend as Model

# The low two bits of -3 are 01, followed by 30 ones.
law sentinel:
  for +x: Nat
  {Model.run(x) == Some{B.matches(True{} <> False{} <> B.ones(30n),x)} : Maybe<&2, Bool>}
