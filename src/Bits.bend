import Base
import ./Signed.bend as Z

# Unsigned words are bit lists with the least significant bit first.
# Keep the executable arithmetic symbolic even for 64-bit magnitudes.
def value(bits: List<&2, Bool>) -> Nat:
  match bits:
    case Nil{}:
      0n
    case False{} <> xs:
      Z.twice(value(xs))
    case True{} <> xs:
      1n+Z.twice(value(xs))

def width(bits: List<&2, Bool>) -> Nat:
  match bits:
    case Nil{}:
      0n
    case b <> xs:
      1n+width(xs)

def shift(n: Nat, x: Nat) -> Nat:
  match n:
    case 0n:
      x
    case 1n+k:
      Z.twice(shift(k, x))

def join(n: Nat, lo: Nat, hi: Nat) -> Nat:
  Nat.add(lo, shift(n, hi))

def zeros(n: Nat, high: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      high
    case 1n+k:
      False{} <> zeros(k, high)

def union(a: List<&2, Bool>, b: List<&2, Bool>) -> List<&2, Bool>:
  match a b:
    case Nil{} bs:
      bs
    case x <> xs Nil{}:
      x <> xs
    case x <> xs y <> ys:
      Bool.or(x, y) <> union(xs, ys)

law shifted:
  for n: Nat
  for bits: List<&2, Bool>
  {value(zeros(n, bits)) == shift(n, value(bits)) : Nat}

def shifted(n, bits):
  match n:
    case 0n:
      {==}
    case 1n+k:
      %shifted(k, bits) : {Z.twice(value(zeros(k, bits))) == Z.twice(_) : Nat}
      {==}

def twice_add(x: Nat, y: Nat) ->
  {Z.twice(Nat.add(x, y)) == Nat.add(Z.twice(x), Z.twice(y)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+i:
      %twice_add(i, y) : {2n+Z.twice(Nat.add(i, y)) == 2n+_ : Nat}
      {==}

# Bitwise OR after widening and shifting the high half has no carry.
law disjoint_or:
  for +lo: List<&2, Bool>
  for hi: List<&2, Bool>
  {value(union(lo, zeros(width(lo), hi))) == join(width(lo), value(lo), value(hi)) : Nat}

def disjoint_or(lo, hi):
  match lo:
    case Nil{}:
      {==}
    case False{} <> xs:
      +hi = hi
      %twice_add(value(xs), shift(width(xs), value(hi))) :
        {Z.twice(value(union(xs, zeros(width(xs), hi)))) == _ : Nat}
      %disjoint_or(xs, hi) :
        {Z.twice(value(union(xs, zeros(width(xs), hi)))) == Z.twice(_) : Nat}
      {==}
    case True{} <> xs:
      +hi = hi
      %twice_add(value(xs), shift(width(xs), value(hi))) :
        {1n+Z.twice(value(union(xs, zeros(width(xs), hi)))) == 1n+_ : Nat}
      %disjoint_or(xs, hi) :
        {1n+Z.twice(value(union(xs, zeros(width(xs), hi)))) == 1n+Z.twice(_) : Nat}
      {==}

def impossible(x: Nat, p: Z.Below(x, 0n)) -> Empty:
  match x:
    case 0n:
      p
    case 1n+n:
      p

def doubled(x: Nat, b: Nat, small: Z.Below(x, 1n+b)) ->
  Z.Below(1n+Z.twice(x), 2n+Z.twice(b)):
  match x b:
    case 0n _:
      Unit{}
    case 1n+i 0n:
      Empty.absurd(Z.Below(1n+Z.twice(1n+i), 2n), impossible(i, small))
    case 1n+i 1n+j:
      doubled(i, j, small)

def lower(x: Nat, b: Nat, small: Z.Below(1n+x, b)) -> Z.Below(x, b):
  match x b:
    case _ 0n:
      match small:
    case 0n 1n+j:
      Unit{}
    case 1n+i 1n+j:
      lower(i, j, small)

law bounded:
  for +bits: List<&2, Bool>
  Z.Below(value(bits), Z.weight(width(bits)))

def bounded(bits):
  match bits:
    case Nil{}:
      Unit{}
    case True{} <> xs:
      doubled(value(xs), Z.mask(width(xs)), bounded(xs))
    case False{} <> xs:
      lower(Z.twice(value(xs)), Z.weight(1n+width(xs)),
        doubled(value(xs), Z.mask(width(xs)), bounded(xs)))

law total_width:
  for +lo: List<&2, Bool>
  for +hi: List<&2, Bool>
  {width(union(lo, zeros(width(lo), hi))) == Nat.add(width(lo), width(hi)) : Nat}

def total_width(lo, hi):
  match lo:
    case Nil{}:
      {==}
    case x <> xs:
      %total_width(xs, hi) :
        {1n+width(union(xs, zeros(width(xs), hi))) == 1n+_ : Nat}
      {==}

# Recover the fixed-width list of bits of any in-range magnitude.
def odd(x: Nat) -> Bool:
  match x:
    case 0n:
      False{}
    case 1n:
      True{}
    case 1n+1n+y:
      odd(y)

def half(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n:
      0n
    case 1n+1n+y:
      1n+half(y)

def digits(n: Nat, +x: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      odd(x) <> digits(k, half(x))

# A narrowing unsigned conversion keeps the low n bits. Logical
# right shift discards those same bits, without rounding up.
def low(n: Nat, x: Nat) -> Nat:
  value(digits(n, x))

def high(n: Nat, x: Nat) -> Nat:
  match n:
    case 0n:
      x
    case 1n+k:
      high(k, half(x))

def push(b: Bool, x: Nat) -> Nat:
  match b:
    case False{}:
      Z.twice(x)
    case True{}:
      1n+Z.twice(x)

def push_step(b: Bool, x: Nat) -> {push(b, 1n+x) == 2n+push(b, x) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def unwind(+x: Nat) -> {push(odd(x), half(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 1n+1n+y:
      %unwind(y) : {push(odd(y), 1n+half(y)) == 2n+_ : Nat}
      push_step(odd(y), half(y))

def halves(x: Nat, b: Nat, small: Z.Below(x, Z.twice(b))) -> Z.Below(half(x), b):
  match x b:
    case 0n 0n:
      match small:
    case 0n 1n+j:
      Unit{}
    case 1n 0n:
      match small:
    case 1n 1n+j:
      Unit{}
    case 1n+1n+i 0n:
      match small:
    case 1n+1n+i 1n+j:
      halves(i, j, small)

def prepend(b: Bool, xs: List<&2, Bool>) ->
  {value(b <> xs) == push(b, value(xs)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law recover:
  for n: Nat
  for +x: Nat
  for fits: Z.Below(x, Z.weight(n))
  {value(digits(n, x)) == x : Nat}

def recover(n, x, fits):
  match n x:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      Empty.absurd({0n == 1n+i : Nat}, impossible(i, fits))
    case 1n+k y:
      +k = k
      %unwind(y) : {value(digits(1n+k, y)) == _ : Nat}
      %recover(k, half(y), halves(y, Z.weight(k), fits)) :
        {value(digits(1n+k, y)) == push(odd(y), _) : Nat}
      prepend(odd(y), digits(k, half(y)))

def size(n: Nat, +x: Nat) -> {width(digits(n, x)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %size(k, half(x)) : {1n+width(digits(k, half(x))) == 1n+_ : Nat}
      {==}

def packed(+n: Nat, lo: Nat, hi: Nat) -> List<&2, Bool>:
  union(digits(n, lo), zeros(n, digits(n, hi)))

law combine:
  for +n: Nat
  for +lo: Nat
  for +hi: Nat
  for left: Z.Below(lo, Z.weight(n))
  for right: Z.Below(hi, Z.weight(n))
  {value(packed(n, lo, hi)) == join(n, lo, hi) : Nat}

def combine(n, lo, hi, left, right):
  %recover(n, lo, left) : {value(packed(n, lo, hi)) == join(n, _, hi) : Nat}
  %recover(n, hi, right) : {value(packed(n, lo, hi)) == join(n, value(digits(n, lo)), _) : Nat}
  %size(n, lo) :
    {value(union(digits(n, lo), zeros(_, digits(n, hi)))) ==
      join(_, value(digits(n, lo)), value(digits(n, hi))) : Nat}
  disjoint_or(digits(n, lo), digits(n, hi))

def packed_width(+n: Nat, +lo: Nat, +hi: Nat) ->
  {width(packed(n, lo, hi)) == Nat.add(n, n) : Nat}:
  %size(n, hi) : {width(packed(n, lo, hi)) == Nat.add(n, _) : Nat}
  %size(n, lo) :
    {width(union(digits(n, lo), zeros(_, digits(n, hi)))) ==
      Nat.add(_, width(digits(n, hi))) : Nat}
  total_width(digits(n, lo), digits(n, hi))

law no_truncation:
  for +n: Nat
  for +lo: Nat
  for +hi: Nat
  for left: Z.Below(lo, Z.weight(n))
  for right: Z.Below(hi, Z.weight(n))
  Z.Below(join(n, lo, hi), Z.weight(Nat.add(n, n)))

def no_truncation(n, lo, hi, left, right):
  %combine(n, lo, hi, left, right) : Z.Below(_, Z.weight(Nat.add(n, n)))
  %packed_width(n, lo, hi) : Z.Below(value(packed(n, lo, hi)), Z.weight(_))
  bounded(packed(n, lo, hi))

def shift_sum(+n: Nat, +a: Nat, +b: Nat) ->
  {shift(n, Nat.add(a, b)) == Nat.add(shift(n, a), shift(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +k = k
      %twice_add(shift(k, a), shift(k, b)) : {Z.twice(shift(k, Nat.add(a, b))) == _ : Nat}
      %shift_sum(k, a, b) : {Z.twice(shift(k, Nat.add(a, b))) == Z.twice(_) : Nat}
      {==}

def shift_twice(n: Nat, m: Nat, x: Nat) ->
  {shift(n, shift(m, x)) == shift(Nat.add(n, m), x) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %shift_twice(k, m, x) : {Z.twice(shift(k, shift(m, x))) == Z.twice(_) : Nat}
      {==}

def associate(x: Nat, y: Nat, z: Nat) ->
  {Nat.add(Nat.add(x, y), z) == Nat.add(x, Nat.add(y, z)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+i:
      %associate(i, y, z) : {1n+Nat.add(Nat.add(i, y), z) == 1n+_ : Nat}
      {==}

# The implementation groups pairs of halves. The specification consumes
# one digit at a time. This reassociates any adjacent pair of fields.
law regroup:
  for +n: Nat
  for +m: Nat
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {join(Nat.add(n, m), join(n, a, b), c) == join(n, a, join(m, b, c)) : Nat}

def regroup(n, m, a, b, c):
  %Equal.sym(Nat, shift(n, join(m, b, c)), Nat.add(shift(n, b), shift(n, shift(m, c))),
             shift_sum(n, b, shift(m, c))) :
    {join(Nat.add(n, m), join(n, a, b), c) == Nat.add(a, _) : Nat}
  %shift_twice(n, m, c) :
    {Nat.add(join(n, a, b), _) == Nat.add(a, Nat.add(shift(n, b), shift(n, shift(m, c)))) : Nat}
  associate(a, shift(n, b), shift(n, shift(m, c)))

# Decompose the low n+k bits at an arbitrary bit boundary. In particular
# this proves a narrowing conversion and a shift reconstruct a word.
def low_step(+n: Nat, +x: Nat) ->
  {push(odd(x), low(n, half(x))) == low(1n+n, x) : Nat}:
  Equal.sym(Nat, low(1n+n, x), push(odd(x), low(n, half(x))),
    prepend(odd(x), digits(n, half(x))))

def push_add(b: Bool, +lo: Nat, +hi: Nat) ->
  {Nat.add(push(b, lo), Z.twice(hi)) == push(b, Nat.add(lo, hi)) : Nat}:
  match b:
    case True{}:
      %twice_add(lo, hi) : {1n+_ == 1n+Z.twice(Nat.add(lo, hi)) : Nat}
      {==}
    case False{}:
      %twice_add(lo, hi) : {_ == Z.twice(Nat.add(lo, hi)) : Nat}
      {==}

law split:
  for +n: Nat
  for +k: Nat
  for +x: Nat
  {join(n, low(n, x), low(k, high(n, x))) == low(Nat.add(n, k), x) : Nat}

def split(n, k, x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +lo = push(odd(x), low(i, half(x)))
      +hi = low(k, high(i, half(x)))
      %low_step(i, x) : {join(1n+i, _, hi) == low(1n+Nat.add(i, k), x) : Nat}
      %low_step(Nat.add(i, k), x) : {join(1n+i, lo, hi) == _ : Nat}
      %split(i, k, half(x)) : {join(1n+i, lo, hi) == push(odd(x), _) : Nat}
      push_add(odd(x), low(i, half(x)), shift(i, hi))

law low_fits:
  for +n: Nat
  for +x: Nat
  Z.Below(low(n, x), Z.weight(n))

def low_fits(n, x):
  %size(n, x) : Z.Below(low(n, x), Z.weight(_))
  bounded(digits(n, x))

# A run of ones denotes either a positive upper bound or the 64-bit
# representation of a negative power of two. Keep the bit count small
# even when the value itself is the minimal or maximal signed i64.
def boundary(negative: Bool, +bits: Nat) -> Nat:
  match negative:
    case True{}:
      shift(bits, Z.mask(Nat.sub(64n, bits)))
    case False{}:
      Z.mask(bits)

def scale_weight(n: Nat, k: Nat) ->
  {shift(n, Z.weight(k)) == Z.weight(Nat.add(n, k)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %scale_weight(i, k) :
        {Z.twice(shift(i, Z.weight(k))) == Z.twice(_) : Nat}
      {==}

# At width n+k, the bit pattern with n trailing zeros and k ones
# represents -2^n because adding its magnitude gives the modulus.
law negative_power:
  for +n: Nat
  for +k: Nat
  {Nat.add(shift(n, 1n), shift(n, Z.mask(k))) == Z.weight(Nat.add(n, k)) : Nat}

def negative_power(n, k):
  +n = n
  +k = k
  %scale_weight(n, k) :
    {Nat.add(shift(n, 1n), shift(n, Z.mask(k))) == _ : Nat}
  Equal.sym(Nat, shift(n, Z.weight(k)), Nat.add(shift(n, 1n), shift(n, Z.mask(k))),
    shift_sum(n, 1n, Z.mask(k)))
