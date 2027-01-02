import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# A wrapping cast keeps the residue for every i32 bit pattern.
law wrapped:
  for +a: Nat
  for +w: Nat
  for width: {w == 8n : Nat}
  {Model.run(a) == S.i8(Nat.mod(a,Z.weight(w))) : S.Value}
