import Base
import ./Model.bend as Model

# Every i32 is greater than or equal to the signed minimum.
law lowest:
  for +a: Nat
  {Model.run(a) == Some{True{}} : Maybe<&2,Bool>}
