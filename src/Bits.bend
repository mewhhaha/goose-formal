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

# A compact literal has a list of seven-bit payloads, lowest first.
# Consume at most the requested width and pad missing high bits by zero.
def prefix_bits(n: Nat, +x: Nat, tail: List<&2,Bool>) -> List<&2,Bool>:
  match n:
    case 0n:
      tail
    case 1n+k:
      odd(x) <> prefix_bits(k,half(x),tail)

def expand(groups: List<&2,Nat>, n: Nat) -> List<&2,Bool>:
  match groups n:
    case Nil{} k:
      zeros(k,Nil{})
    case x <> xs 7n+k:
      prefix_bits(7n,x,expand(xs,k))
    case x <> xs k:
      digits(k,x)

def truncate(n: Nat, bits: List<&2,Bool>) -> List<&2,Bool>:
  match n bits:
    case 0n _:
      Nil{}
    case 1n+k Nil{}:
      False{} <> zeros(k,Nil{})
    case 1n+k b <> xs:
      b <> truncate(k,xs)

def unit64(+n: Nat) -> List<&2,Bool>:
  zeros(n,True{} <> zeros(Nat.sub(63n,n),Nil{}))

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

# Process the low bit of each operand before dividing both by two.
def exclusive_bits(n: Nat, +x: Nat, +y: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      push(Bool.xor(odd(y),odd(x)),exclusive_bits(k,half(x),half(y)))

# Delay the bit computation while the right operand is unknown.
def exclusive(n: Nat, x: Nat, y: Nat) -> Nat:
  match y:
    case 0n:
      exclusive_bits(n,x,0n)
    case 1n+t:
      exclusive_bits(n,x,1n+t)

# In a branch such as (hash ^ -1), reduce the negative literal only
# when its left operand is known. While checking open machine code the
# exponent is small, but expanding the all-ones value in unary is not.
def xor_negative(x: Nat, k: Nat) -> Nat:
  match x:
    case 0n:
      exclusive(64n,0n,boundary(True{},k))
    case 1n+y:
      exclusive(64n,1n+y,boundary(True{},k))

def xor_boundary(x: Nat, k: Nat) ->
  {xor_negative(x,k) == exclusive(64n,x,boundary(True{},k)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

# Bitwise AND stops when the mask is exhausted. This keeps small flags
# cheap even on a large word. The second definition is its specification
# on lists of bits, without the early return.
def masked(n: Nat, +x: Nat, y: Nat) -> Nat:
  match n y:
    case 0n _:
      0n
    case 1n+k 0n:
      0n
    case 1n+k 1n+m:
      +m = m
      push(Bool.and(odd(1n+m),odd(x)),masked(k,half(x),half(1n+m)))

def xor(xs: List<&2,Bool>, ys: List<&2,Bool>) -> List<&2,Bool>:
  match xs ys:
    case a <> left b <> right:
      Bool.xor(a,b) <> xor(left,right)
    case _ _:
      Nil{}

def intersect(xs: List<&2,Bool>, ys: List<&2,Bool>) -> List<&2,Bool>:
  match xs ys:
    case a <> left b <> right:
      Bool.and(b,a) <> intersect(left,right)
    case _ _:
      Nil{}

def ones(n: Nat) -> List<&2,Bool>:
  match n:
    case 0n: Nil{}
    case 1n+m: True{} <> ones(m)

# Materializing ~3 as a unary Nat before masking the other operand
# makes even an open expression enormous. Keep the mask in bits.
def cleared(+n: Nat, old: Nat, mask: Nat) -> Nat:
  keep = truncate(n,xor(digits(n,mask),ones(n)))
  value(intersect(digits(n,old),keep))

def and_not(n: Nat, old: Nat, mask: Nat) -> Nat:
  match old:
    case 0n: cleared(n,0n,mask)
    case 1n+t: cleared(n,1n+t,mask)

def and_not_bits(+n: Nat, +old: Nat, +mask: Nat) ->
  {and_not(n,old,mask) == cleared(n,old,mask) : Nat}:
  match old:
    case 0n: {==}
    case 1n+t: {==}

# Compare a natural with a compact pattern without constructing the
# natural on the right. Reject any remaining high bits of the input.
def matches(bits: List<&2,Bool>, +x: Nat) -> Bool:
  match bits:
    case Nil{}:
      Nat.is_eq(x,0n)
    case True{} <> xs:
      Bool.and(odd(x),matches(xs,half(x)))
    case False{} <> xs:
      Bool.and(Bool.not(odd(x)),matches(xs,half(x)))

def clear(n: Nat, x: Nat) -> {0n == Z.twice(masked(n,x,0n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      {==}

law and_digits:
  for +n: Nat
  for +x: Nat
  for +y: Nat
  {masked(n,x,y) == value(intersect(digits(n,x),digits(n,y))) : Nat}

def and_digits(n,x,y):
  match n y:
    case 0n _:
      {==}
    case 1n+k 0n:
      +x = x
      +k = k
      %and_digits(k,half(x),0n) : {0n == Z.twice(_) : Nat}
      clear(k,half(x))
    case 1n+k 1n+m:
      +x = x
      +m = m
      +k = k
      +bit = Bool.and(odd(1n+m),odd(x))
      +tail = intersect(digits(k,half(x)),digits(k,half(1n+m)))
      +word = push(bit,masked(k,half(x),half(1n+m)))
      %Equal.sym(Nat,value(bit <> tail),push(bit,value(tail)),prepend(bit,tail)) :
        {word == _ : Nat}
      %and_digits(k,half(x),half(1n+m)) : {word == push(bit,_) : Nat}
      {==}

# Compact one-bit masks, including flags far above bit 32.
def test(k: Nat, x: Nat) -> Bool:
  odd(high(k,x))

# Defer the large weight until the selected bit is known.
def place(k: Nat, selected: Bool) -> Nat:
  match selected:
    case True{}:
      Z.weight(k)
    case False{}:
      0n

def single(+k: Nat, x: Nat) -> Nat:
  place(k,test(k,x))

def even(n: Nat) -> {odd(Z.twice(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      even(m)

def halve(n: Nat) -> {half(Z.twice(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %halve(m) : {1n+half(Z.twice(m)) == 1n+_ : Nat}
      {==}

def twice_bit(+b: Bool, +k: Nat) ->
  {Z.twice(place(k,b)) ==
    place(1n+k,b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def last_bit(+b: Bool, n: Nat, x: Nat) ->
  {push(Bool.and(True{},b),masked(n,x,0n)) == place(0n,b) : Nat}:
  match b n:
    case True{} 0n:
      {==}
    case True{} 1n+k:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+k:
      {==}

law one_hot:
  for +k: Nat
  for +extra: Nat
  for +x: Nat
  {masked(Nat.add(k,1n+extra),x,Z.weight(k)) == single(k,x) : Nat}

def one_hot(k,extra,x):
  match k:
    case 0n:
      +x = x
      last_bit(odd(x),extra,half(x))
    case 1n+i:
      +x = x
      +i = i
      +extra = extra
      +n = Nat.add(i,1n+extra)
      +m = Z.weight(i)
      +goal = single(1n+i,x)
      %Equal.sym(Bool,odd(Z.twice(m)),False{},even(m)) :
        {push(Bool.and(_,odd(x)),masked(n,half(x),half(Z.twice(m)))) == goal : Nat}
      %Equal.sym(Nat,half(Z.twice(m)),m,halve(m)) :
        {Z.twice(masked(n,half(x),_)) == goal : Nat}
      %Equal.sym(Nat,masked(n,half(x),m),single(i,half(x)),one_hot(i,extra,half(x))) :
        {Z.twice(_) == goal : Nat}
      twice_bit(test(i,half(x)),i)

def present(+b: Bool, +k: Nat) ->
  {Nat.is_ne(place(k,b),0n) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law masked_bit:
  for +k: Nat
  for +extra: Nat
  for +x: Nat
  {Nat.is_ne(masked(Nat.add(k,1n+extra),x,Z.weight(k)),0n) == test(k,x) : Bool}

def masked_bit(k,extra,x):
  +k = k
  +x = x
  +extra = extra
  %Equal.sym(Nat,masked(Nat.add(k,1n+extra),x,Z.weight(k)),single(k,x),one_hot(k,extra,x)) :
    {Nat.is_ne(_,0n) == test(k,x) : Bool}
  present(test(k,x),k)

# Extending a signed word copies its top bit into all added bits.
# Keep the new high part under the sign test until the bit is known.
def fill(sign: Bool, width: Nat, extra: Nat, x: Nat) -> Nat:
  match sign:
    case True{}:
      Nat.add(shift(width,Z.mask(extra)),x)
    case False{}:
      x

def extend(+top: Nat, extra: Nat, +x: Nat) -> Nat:
  fill(Z.high(top,x),1n+top,extra,x)

# A signed representation x at width w denotes x - sign * 2^w.
# Moving both subtractions across the equality leaves natural sums.
def bias(sign: Bool, width: Nat) -> Nat:
  match sign:
    case True{}:
      Z.weight(width)
    case False{}:
      0n

def unit_weight(n: Nat) -> {shift(n,1n) == Z.weight(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %unit_weight(i) : {Z.twice(shift(i,1n)) == Z.twice(_) : Nat}
      {==}

def preserved(+sign: Bool, +width: Nat, +extra: Nat, +x: Nat) ->
  {Nat.add(bias(sign,width),fill(sign,width,extra,x)) ==
   Nat.add(bias(sign,Nat.add(width,extra)),x) : Nat}:
  match sign:
    case False{}:
      {==}
    case True{}:
      %negative_power(width,extra) :
        {Nat.add(Z.weight(width),Nat.add(shift(width,Z.mask(extra)),x)) == Nat.add(_,x) : Nat}
      %unit_weight(width) :
        {Nat.add(_,Nat.add(shift(width,Z.mask(extra)),x)) ==
         Nat.add(Nat.add(shift(width,1n),shift(width,Z.mask(extra))),x) : Nat}
      Equal.sym(Nat,Nat.add(Nat.add(shift(width,1n),shift(width,Z.mask(extra))),x),
        Nat.add(shift(width,1n),Nat.add(shift(width,Z.mask(extra)),x)),
        associate(shift(width,1n),shift(width,Z.mask(extra)),x))

law signed_extension:
  for +top: Nat
  for +extra: Nat
  for +x: Nat
  {Nat.add(bias(Z.high(top,x),1n+top),extend(top,extra,x)) ==
   Nat.add(bias(Z.high(top,x),Nat.add(1n+top,extra)),x) : Nat}

def signed_extension(top, extra, x):
  +top = top
  +x = x
  preserved(Z.high(top,x),1n+top,extra,x)

# Equality of magnitudes splits into a parity check followed by
# equality of the remaining magnitudes. Neither input needs a bound.
def and_false(x: Bool) -> {Bool.and(x,False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def same_bit(b: Bool, x: Nat) -> Bool:
  match b:
    case True{}:
      odd(x)
    case False{}:
      Bool.not(odd(x))

def check_bit(+b: Bool, +x: Nat, +k: Nat) ->
  {Bool.and(same_bit(b,x),Nat.is_eq(half(x),k)) == Nat.is_eq(x,push(b,k)) : Bool}:
  match b x k:
    case True{} 0n 0n:
      {==}
    case True{} 0n 1n+n:
      {==}
    case True{} 1n 0n:
      {==}
    case True{} 1n 1n+n:
      {==}
    case True{} 2n+y 0n:
      and_false(odd(y))
    case True{} 2n+y 1n+n:
      check_bit(True{},y,n)
    case False{} 0n 0n:
      {==}
    case False{} 0n 1n+n:
      {==}
    case False{} 1n 0n:
      {==}
    case False{} 1n 1n+n:
      {==}
    case False{} 2n+y 0n:
      and_false(Bool.not(odd(y)))
    case False{} 2n+y 1n+n:
      check_bit(False{},y,n)

law matches_value:
  for +bits: List<&2,Bool>
  for +x: Nat
  {matches(bits,x) == Nat.is_eq(x,value(bits)) : Bool}

def matches_value(bits,x):
  match bits:
    case Nil{}:
      {==}
    case True{} <> xs:
      +xs = xs
      +x = x
      %Equal.sym(Bool,matches(xs,half(x)),Nat.is_eq(half(x),value(xs)),matches_value(xs,half(x))) :
        {Bool.and(odd(x),_) == Nat.is_eq(x,value(True{} <> xs)) : Bool}
      check_bit(True{},x,value(xs))
    case False{} <> xs:
      +xs = xs
      +x = x
      %Equal.sym(Bool,matches(xs,half(x)),Nat.is_eq(half(x),value(xs)),matches_value(xs,half(x))) :
        {Bool.and(Bool.not(odd(x)),_) == Nat.is_eq(x,value(False{} <> xs)) : Bool}
      check_bit(False{},x,value(xs))

def prefix_value(+n: Nat, +x: Nat, +tail: List<&2,Bool>) ->
  {join(n,low(n,x),value(tail)) == value(prefix_bits(n,x,tail)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +lo = low(i,half(x))
      +hi = value(tail)
      +xs = prefix_bits(i,half(x),tail)
      %low_step(i,x) : {join(1n+i,_,hi) == value(odd(x) <> xs) : Nat}
      %Equal.sym(Nat,value(odd(x) <> xs),push(odd(x),value(xs)),prepend(odd(x),xs)) :
        {join(1n+i,push(odd(x),lo),hi) == _ : Nat}
      %prefix_value(i,half(x),tail) :
        {join(1n+i,push(odd(x),lo),hi) == push(odd(x),_) : Nat}
      push_add(odd(x),lo,shift(i,hi))

def payload_width(groups: List<&2,Nat>, extra: Nat) -> Nat:
  match groups:
    case Nil{}:
      extra
    case x <> xs:
      7n+payload_width(xs,extra)

def payload_value(groups: List<&2,Nat>) -> Nat:
  match groups:
    case Nil{}:
      0n
    case x <> xs:
      join(7n,low(7n,x),payload_value(xs))

def padded(n: Nat) -> {0n == value(zeros(n,Nil{})) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %padded(k) : {0n == Z.twice(_) : Nat}
      {==}

# At any sufficient width the interpreter reads exactly the base-128
# value of the payloads. Extra high bits make no difference.
law expand_value:
  for +groups: List<&2,Nat>
  for +extra: Nat
  {payload_value(groups) == value(expand(groups,payload_width(groups,extra))) : Nat}

def expand_value(groups,extra):
  match groups:
    case Nil{}:
      padded(extra)
    case x <> xs:
      +xs = xs
      +x = x
      +extra = extra
      +rest = expand(xs,payload_width(xs,extra))
      %Equal.sym(Nat,payload_value(xs),value(rest),expand_value(xs,extra)) :
        {join(7n,low(7n,x),_) == value(prefix_bits(7n,x,rest)) : Nat}
      prefix_value(7n,x,rest)

law unit_value:
  for +n: Nat
  {value(unit64(n)) == Z.weight(n) : Nat}

def unit_value(n):
  +n = n
  +tail = zeros(Nat.sub(63n,n),Nil{})
  %Equal.sym(Nat,value(unit64(n)),shift(n,value(True{} <> tail)),shifted(n,True{} <> tail)) :
    {_ == Z.weight(n) : Nat}
  %padded(Nat.sub(63n,n)) : {shift(n,1n+Z.twice(_)) == Z.weight(n) : Nat}
  unit_weight(n)

# Moving truncation inside a shift avoids expanding large answers.
law low_shift:
  for +k: Nat
  for +extra: Nat
  for +x: Nat
  {low(Nat.add(k,extra),shift(k,x)) == shift(k,low(extra,x)) : Nat}

def low_shift(k,extra,x):
  match k:
    case 0n: {==}
    case 1n++n:
      +v = shift(n,x)
      +w = Nat.add(n,extra)
      +goal = Z.twice(shift(n,low(extra,x)))
      %low_step(w,Z.twice(v)) : {_ == goal : Nat}
      %Equal.sym(Bool,odd(Z.twice(v)),False{},even(v)) :
        {push(_,low(w,half(Z.twice(v)))) == goal : Nat}
      %Equal.sym(Nat,half(Z.twice(v)),v,halve(v)) :
        {Z.twice(low(w,_)) == goal : Nat}
      %low_shift(n,extra,x) : {Z.twice(low(w,v)) == Z.twice(_) : Nat}
      {==}

# Delay the 64-bit expansion while the interpreter compares symbolic operands.
def word_or(+width: Nat, a: Nat, b: Nat) -> Nat:
  match a:
    case 0n: value(union(digits(width,0n),digits(width,b)))
    case 1n+n: value(union(digits(width,1n+n),digits(width,b)))

def word_or_bits(+width: Nat, +a: Nat, +b: Nat) ->
  {word_or(width,a,b) == value(union(digits(width,a),digits(width,b))) : Nat}:
  match a:
    case 0n: {==}
    case 1n+n: {==}

def disjoin(width: Nat, a: Nat, b: Nat) -> Nat:
  match width:
    case 64n: word_or(64n,a,b)
    case +n: value(union(digits(n,a),digits(n,b)))

# Compact signed immediates use the same low-bit-first representation
# as flags. Materialize only a single payload group at a time.
def endpoint(negative: Bool,+k: Nat) -> List<&2,Bool>:
  match negative:
    case True{}: zeros(k,ones(Nat.sub(64n,k)))
    case False{}: truncate(64n,ones(k))

def skip(n: Nat,bits: List<&2,Bool>) -> List<&2,Bool>:
  match n bits:
    case 0n rest: rest
    case 1n+n Nil{}: Nil{}
    case 1n+n b <> rest: skip(n,rest)

def at(k: Nat,bits: List<&2,Bool>) -> Bool:
  match k bits:
    case _ Nil{}: False{}
    case 0n b <> rest: b
    case 1n+n b <> rest: at(n,rest)

def pad(n: Nat,+sign: Bool,bits: List<&2,Bool>) -> List<&2,Bool>:
  match n bits:
    case 0n _: Nil{}
    case 1n+k Nil{}: sign <> pad(k,sign,Nil{})
    case 1n+k b <> rest: b <> pad(k,sign,rest)

def uniform(+sign: Bool,bits: List<&2,Bool>) -> Bool:
  match bits:
    case Nil{}: True{}
    case False{} <> rest: Bool.and(Bool.not(sign),uniform(sign,rest))
    case True{} <> rest: Bool.and(sign,uniform(sign,rest))

# Signed bounds against -2^k and 2^k depend on the bits above
# the payload. The opposite sign always satisfies the bound.
def fits_above(k: Nat,+bits: List<&2,Bool>) -> Bool:
  Bool.or(Bool.not(at(63n,bits)),uniform(True{},skip(k,bits)))

def fits_below(top: Nat,k: Nat,+bits: List<&2,Bool>) -> Bool:
  Bool.or(at(top,bits),uniform(False{},skip(k,bits)))

# Compare two signed words of the same width, lowest bit first. The most
# significant unequal bit decides the order. At the sign bit a one
# denotes the smaller number. Equal words give the last argument.
def signed_below(xs: List<&2,Bool>,ys: List<&2,Bool>,less: Bool) -> Bool:
  match xs ys:
    case +x <> Nil{} y <> Nil{}: Bool.pick(Bool,Bool.xor(x,y),x,less)
    case x <> xs +y <> ys: signed_below(xs,ys,Bool.pick(Bool,Bool.xor(x,y),y,less))
    case _ _: False{}

# The same for unsigned words, where a one is larger at every place.
def unsigned_below(xs: List<&2,Bool>,ys: List<&2,Bool>,less: Bool) -> Bool:
  match xs ys:
    case +x <> xs +y <> ys: unsigned_below(xs,ys,Bool.pick(Bool,Bool.xor(x,y),y,less))
    case Nil{} Nil{}: less
    case _ _: False{}

def signed32(+bits: List<&2,Bool>) -> List<&2,Bool>:
  pad(64n,at(31n,bits),truncate(32n,bits))

def payload(+sign: Bool,+bits: List<&2,Bool>) -> Nat:
  value(pad(7n,sign,bits))

def groups(room: Nat,+sign: Bool,+bits: List<&2,Bool>) -> List<&2,Nat>:
  match room:
    case 0n: Nil{}
    case 1n+n:
      +b = payload(sign,bits)
      Bool.pick(List<&2,Nat>,uniform(sign,skip(6n,bits)),[b],(128n+b) <> groups(n,sign,skip(7n,bits)))

def signed_groups(+bits: List<&2,Bool>) -> List<&2,Nat>:
  groups(10n,at(63n,bits),truncate(64n,bits))
