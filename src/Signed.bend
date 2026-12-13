import Base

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

def Below(n: Nat, bound: Nat) -> Type:
  match n bound:
    case _ 0n:
      Empty
    case 0n 1n+b:
      Unit
    case 1n+p 1n+b:
      Below(p, b)
