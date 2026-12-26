import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# Outside the signed range the source faults, including when the
# low 16 bits alone would represent a different valid result.
law outcome:
  for +a: Nat
  {Model.run(a) == S.within(Nat.is_eq(B.extend(15n,48n,B.low(16n,a)),a),S.i16(B.low(16n,a))) : S.Value}
