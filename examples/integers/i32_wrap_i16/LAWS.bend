import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# A wrapping cast keeps the residue for every i32 bit pattern.
law wrapped:
  for +a: Nat
  for +w: Nat
  for width: {w == 16n : Nat}
  {Model.run(a) == S.i16(Nat.mod(a,Z.weight(w))) : S.Value}
