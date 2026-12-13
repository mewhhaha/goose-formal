import Base
import ./Model.bend as Model

# len is the byte count. at and size are the unsigned views of i64 inputs.
# The sum in this specification is mathematical and cannot overflow.
law range_exact:
  for len: Nat
  for at: Nat
  for size: Nat
  {Model.run(len, at, size) == Some{Nat.is_le(Nat.add(at, size), len)} : Maybe<&2, Bool>}

# A signed word split into its sign bit and the remaining low bits.
# For i64 the sign bit has weight 2^63. No materialized huge numeral is
# needed. The law holds for any sign weight above the slice length.
type Signed is Data:
  Nonnegative{low: Nat}
  Negative{low: Nat}

def unsigned(weight: Nat, x: Signed) -> Nat:
  match x:
    case Nonnegative{low}:
      low
    case Negative{low}:
      Nat.add(weight, low)

def fits(len: Nat, at: Signed, size: Signed) -> Bool:
  match at size:
    case Nonnegative{a} Nonnegative{s}:
      Nat.is_le(Nat.add(a, s), len)
    case _ _:
      False{}

def Below(n: Nat, bound: Nat) -> Type:
  match n bound:
    case _ 0n:
      Empty
    case 0n 1n+b:
      Unit
    case 1n+p 1n+b:
      Below(p, b)

law signed_range:
  for len: Nat
  for +weight: Nat
  for at: Signed
  for size: Signed
  for valid: Below(len, weight)
  {Model.run(len, unsigned(weight, at), unsigned(weight, size)) == Some{fits(len, at, size)} : Maybe<&2, Bool>}
