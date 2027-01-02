import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# n is the two's-complement i32 pattern. Adding or subtracting 2^32
# cannot change its residue modulo 8.
law wrapped:
  for +a: Nat
  for +n: Nat
  {Model.run(a,n) == S.word(Nat.mod(B.shift(Nat.mod(n,8n),a),256n)) : S.Value}
