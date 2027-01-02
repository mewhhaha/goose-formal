import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

law value:
  for +a: Nat
  for +b: Nat
  {Model.run(a,b) == S.word(B.value(B.union(B.digits(16n,a),B.digits(16n,b)))) : S.Value}

law idempotent:
  for +a: Nat
  {Model.run(a,a) == S.word(B.low(16n,a)) : S.Value}
