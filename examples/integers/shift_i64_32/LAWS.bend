import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# Even a negative i32 count contributes only its low six bits.
law wrapped:
  for +a: Nat
  for +n: Nat
  for +w: Nat
  for width: {w == 64n : Nat}
  {Model.run(a,n) == S.word(Nat.mod(B.shift(Nat.mod(n,64n),a),Z.weight(w))) : S.Value}
