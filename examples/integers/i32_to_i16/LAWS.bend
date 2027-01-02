import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# The original i32 and the low 16 bits must represent the same signed
# value. Compare them at a common width, including on rejected inputs.
def result(wide: Nat,+low: Nat) -> S.Value:
  S.within(Nat.is_eq(B.extend(15n,48n,low),wide),S.i16(low))

law outcome:
  for +a: Nat
  {Model.run(a) == result(B.extend(31n,32n,a),B.low(16n,a)) : S.Value}
