import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L

# A run of n low ones in a wider word selects exactly n low bits.
def one(n: Nat) -> {B.odd(1n+Z.twice(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      one(m)

def next(n: Nat) -> {B.half(1n+Z.twice(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %next(m) : {1n+B.half(1n+Z.twice(m)) == 1n+_ : Nat}
      {==}

law low_mask:
  for +n: Nat
  for +extra: Nat
  for +x: Nat
  {B.masked(Nat.add(n,extra),x,Z.mask(n)) == B.low(n,x) : Nat}

def low_mask(n,extra,x):
  match n extra:
    case 0n 0n:
      {==}
    case 0n 1n+e:
      {==}
    case 1n+k m:
      +k = k
      +m = m
      +lhs = B.masked(Nat.add(1n+k,m),x,Z.mask(1n+k))
      %B.low_step(k,x) : {lhs == _ : Nat}
      %low_mask(k,m,B.half(x)) : {lhs == B.push(B.odd(x),_) : Nat}
      %one(Z.mask(k)) :
        {lhs == B.push(Bool.and(_,B.odd(x)),B.masked(Nat.add(k,m),B.half(x),Z.mask(k))) : Nat}
      %next(Z.mask(k)) :
        {lhs == B.push(Bool.and(B.odd(Z.mask(1n+k)),B.odd(x)),B.masked(Nat.add(k,m),B.half(x),_)) : Nat}
      {==}

def cast(+width: Nat, +x: Nat, fits: {Nat.is_lt(x,Z.weight(width)) == True{} : Bool} & Z.Below(x,Z.weight(width))) ->
  {S.checked_narrow(S.Word{width},S.Word{x}) == S.word(x) : S.Value}:
  (lt,_) = fits
  %lt : {S.checked_narrow(S.Word{width},S.Word{x}) == S.within(_,S.word(x)) : S.Value}
  %Z.within(width,x) : {S.checked_narrow(S.Word{width},S.Word{x}) == S.within(_,S.word(x)) : S.Value}
  {==}

law masked_cast:
  for +n: Nat
  for +extra: Nat
  for +x: Nat
  {S.checked_narrow(S.Word{n},S.Word{B.masked(Nat.add(n,extra),x,Z.mask(n))}) ==
   S.word(B.low(n,x)) : S.Value}

def masked_cast(n,extra,x):
  %Equal.sym(Nat,B.masked(Nat.add(n,extra),x,Z.mask(n)),B.low(n,x),low_mask(n,extra,x)) :
    {S.checked_narrow(S.Word{n},S.Word{_}) == S.word(B.low(n,x)) : S.Value}
  cast(n,B.low(n,x),L.in_range(B.low(n,x),Z.weight(n),B.low_fits(n,x)))

# A second conversion to a width at least as large preserves the value.
law retain:
  for +n: Nat
  for +extra: Nat
  for +x: Nat
  {B.low(Nat.add(n,extra),B.low(n,x)) == B.low(n,x) : Nat}

def retain(n,extra,x):
  B.recover(Nat.add(n,extra),B.low(n,x),
    %A.limit(n,extra) : Z.Below(B.low(n,x),_)
    A.room(B.low(n,x),Z.weight(n),B.shift(n,Z.mask(extra)),B.low_fits(n,x)))

def low_bit(+b: Bool, x: Nat) -> {B.odd(B.push(b,x)) == b : Bool}:
  match b:
    case True{}:
      one(x)
    case False{}:
      B.even(x)

def rest(b: Bool, +x: Nat) -> {B.half(B.push(b,x)) == x : Nat}:
  match b:
    case True{}:
      next(x)
    case False{}:
      B.halve(x)

# Splitting the truncated word recovers both low chunks. This relates
# direct shifts by byte offsets to a writer that splits into halves.
law upper:
  for +n: Nat
  for +k: Nat
  for +x: Nat
  {B.high(n,B.low(Nat.add(n,k),x)) == B.low(k,B.high(n,x)) : Nat}

def upper(n,k,x):
  match n:
    case 0n:
      {==}
    case 1n+w:
      +w = w
      +a = B.low(Nat.add(w,k),B.half(x))
      +goal = B.low(k,B.high(w,B.half(x)))
      %B.low_step(Nat.add(w,k),x) :
        {B.high(1n+w,_) == goal : Nat}
      %Equal.sym(Nat,B.half(B.push(B.odd(x),a)),a,rest(B.odd(x),a)) :
        {B.high(w,_) == goal : Nat}
      upper(w,k,B.half(x))

def kept_bit(+n: Nat, +b: Bool, +x: Nat) ->
  {B.low(1n+n,B.push(b,x)) == B.push(b,B.low(n,x)) : Nat}:
  %B.low_step(n,B.push(b,x)) :
    {_ == B.push(b,B.low(n,x)) : Nat}
  %low_bit(b,x) :
    {B.push(B.odd(B.push(b,x)),B.low(n,B.half(B.push(b,x)))) == B.push(_,B.low(n,x)) : Nat}
  %rest(b,x) :
    {B.push(B.odd(B.push(b,x)),B.low(n,B.half(B.push(b,x)))) == B.push(B.odd(B.push(b,x)),B.low(n,_)) : Nat}
  {==}

law lower:
  for +n: Nat
  for +k: Nat
  for +x: Nat
  {B.low(n,B.low(Nat.add(n,k),x)) == B.low(n,x) : Nat}

def lower(n,k,x):
  match n:
    case 0n:
      {==}
    case 1n+w:
      +w = w
      +a = B.low(Nat.add(w,k),B.half(x))
      %B.low_step(Nat.add(w,k),x) :
        {B.low(1n+w,_) == B.low(1n+w,x) : Nat}
      %B.low_step(w,x) :
        {B.low(1n+w,B.push(B.odd(x),a)) == _ : Nat}
      %lower(w,k,B.half(x)) :
        {B.low(1n+w,B.push(B.odd(x),a)) == B.push(B.odd(x),_) : Nat}
      kept_bit(w,B.odd(x),a)
