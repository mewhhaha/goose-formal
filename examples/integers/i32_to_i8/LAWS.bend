import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# The original i32 and the low 8 bits must represent the same signed
# value. Compare them at a common width, including on rejected inputs.
def result(wide: Nat,+low: Nat) -> S.Value:
  S.within(Nat.is_eq(B.extend(7n,56n,low),wide),S.i8(low))

law outcome:
  for +a: Nat
  {Model.run(a) == result(B.extend(31n,32n,a),B.low(8n,a)) : S.Value}
