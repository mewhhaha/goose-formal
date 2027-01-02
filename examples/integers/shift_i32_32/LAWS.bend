import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# Subtracting 2^32 for a negative count leaves its residue modulo 32 unchanged.
law wrapped:
  for +a: Nat
  for +n: Nat
  for +w: Nat
  for width: {w == 32n : Nat}
  {Model.run(a,n) == S.word(Nat.mod(B.shift(Nat.mod(n,32n),a),Z.weight(w))) : S.Value}
