import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# Outside the signed range the source faults, including when the
# low 8 bits alone would represent a different valid result.
law outcome:
  for +a: Nat
  {Model.run(a) == S.within(Nat.is_eq(B.extend(7n,56n,B.low(8n,a)),a),S.i8(B.low(8n,a))) : S.Value}
