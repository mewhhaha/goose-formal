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

def intersect(xs: List<&2,Bool>, ys: List<&2,Bool>) -> List<&2,Bool>:
  match xs ys:
    case a <> left b <> right:
      Bool.and(b,a) <> intersect(left,right)
    case _ _:
      Nil{}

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
