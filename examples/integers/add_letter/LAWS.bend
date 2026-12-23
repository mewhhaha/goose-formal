import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

law wrapped:
  for +a: Nat
  for +n: Nat
  for width: {n == 8n : Nat}
  {Model.run(a) == S.word(Nat.mod(Nat.add(a,32n),Z.weight(n))) : S.Value}
