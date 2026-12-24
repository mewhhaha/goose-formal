import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

law wrapped:
  for +a: Nat
  for +b: Nat
  for +n: Nat
  for width: {n == 8n : Nat}
  {Model.run(a,b) == S.word(Nat.mod(Nat.add(a,b),Z.weight(n))) : S.Value}
