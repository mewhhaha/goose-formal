import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

law flags:
  for +a: Nat
  for +b: Nat
  {Model.run(a,b) == S.word(B.value(B.union(B.digits(8n,a),B.digits(8n,b)))) : S.Value}
