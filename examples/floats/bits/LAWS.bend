import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# The result is the 64-bit pattern of the value itself. This includes the
# sign of zero and the sign and payload of a NaN.
law bits:
  for +value: Nat
  {Model.run(value) == S.word(S.bits64(value)) : S.Value}
