import Base
import ./Bits.bend as B
import ./Model.bend as Model

law high:
  for +x: Nat
  {Model.run(x) == Some{B.test(31n,x)} : Maybe<&2,Bool>}
