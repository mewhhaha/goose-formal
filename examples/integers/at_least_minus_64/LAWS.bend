import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# The 32-bit comparison must agree with the compact lower bound used
# by the compiler's wb_i32 after it wraps its i64 argument.
law lower:
  for +a: Nat
  {Model.run(B.low(32n,a)) == Some{S.lower_bound(6n,B.extend(31n,32n,B.low(32n,a)))} : Maybe<&2,Bool>}
