import Base
import ./Signed.bend as Z
import ./Model.bend as Model

# len is the byte count. at and size are the unsigned views of i64 inputs.
# The sum in this specification is mathematical and cannot overflow.
law range_exact:
  for len: Nat
  for at: Nat
  for size: Nat
  {Model.run(len, at, size) == Some{Nat.is_le(Nat.add(at, size), len)} : Maybe<&2, Bool>}

def fits(len: Nat, at: Z.Signed, size: Z.Signed) -> Bool:
  match at size:
    case Z.Nonnegative{a} Z.Nonnegative{s}:
      Nat.is_le(Nat.add(a, s), len)
    case _ _:
      False{}

law signed_range:
  for len: Nat
  for +weight: Nat
  for at: Z.Signed
  for size: Z.Signed
  for valid: Z.Below(len, weight)
  {Model.run(len, Z.unsigned(weight, at), Z.unsigned(weight, size)) == Some{fits(len, at, size)} : Maybe<&2, Bool>}
