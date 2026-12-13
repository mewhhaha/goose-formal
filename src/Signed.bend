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

# A word is in the negative half when shifting out its low bits leaves
# a nonzero quotient. No conversion needs to expand the numeral 2^63.
def high(bits: Nat, n: Nat) -> Bool:
  match bits n:
    case _ 0n:
      False{}
    case 0n 1n+p:
      True{}
    case 1n+w 1n+p:
      high(w, Nat.div(1n+p, 2n))

def twice(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+y:
      1n+1n+twice(y)

# Represent the sign weight by its predecessor so its positivity
# reduces even when the number of bits is symbolic.
def mask(bits: Nat) -> Nat:
  match bits:
    case 0n:
      0n
    case 1n+w:
      1n+twice(mask(w))

def weight(bits: Nat) -> Nat:
  1n+mask(bits)

def quotient(x: Nat, start: Nat) -> Nat:
  Nat.div.go(Nat.divmod.go(x, 1n, start, 0n))

def bump(x: Nat, start: Nat) ->
  {quotient(x, 1n+start) == 1n+quotient(x, start) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 1n+1n+y:
      bump(y, 1n+start)

def shift(x: Nat, bound: Nat) ->
  {Nat.is_ge(Nat.div(x, 2n), bound) == Nat.is_ge(x, twice(bound)) : Bool}:
  match x bound:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n 0n:
      {==}
    case 1n 1n+b:
      {==}
    case 1n+1n+y 0n:
      +y = y
      %Equal.sym(Nat, Nat.div(1n+1n+y, 2n), 1n+Nat.div(y, 2n), bump(y, 0n)) :
        {Nat.is_ge(_, 0n) == True{} : Bool}
      {==}
    case 1n+1n+y 1n+b:
      +y = y
      %Equal.sym(Nat, Nat.div(1n+1n+y, 2n), 1n+Nat.div(y, 2n), bump(y, 0n)) :
        {Nat.is_ge(_, 1n+b) == Nat.is_ge(y, twice(b)) : Bool}
      shift(y, b)

law sign_threshold:
  for bits: Nat
  for x: Nat
  {high(bits, x) == Nat.is_ge(x, weight(bits)) : Bool}

def sign_threshold(bits, x):
  match bits x:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 1n+1n+n:
      {==}
    case 1n+w 0n:
      {==}
    case 1n+w 1n+n:
      +n = n
      +w = w
      Equal.trans(Bool, high(w, Nat.div(1n+n, 2n)), Nat.is_ge(Nat.div(1n+n, 2n), weight(w)),
        Nat.is_ge(1n+n, weight(1n+w)), sign_threshold(w, Nat.div(1n+n, 2n)), shift(1n+n, weight(w)))

# With equal signs, unsigned bit-pattern order is already signed order.
def order(left: Bool, right: Bool, a: Nat, b: Nat) -> Cmp:
  match left right:
    case True{} False{}:
      LT{}
    case False{} True{}:
      GT{}
    case _ _:
      Nat.cmp(a, b)

def compare(+a: Nat, +b: Nat) -> Cmp:
  order(high(63n, a), high(63n, b), a, b)
