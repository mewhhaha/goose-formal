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

# Equality with an even number. Bit zero must be clear and the
# remaining digits must match exactly.
def even_equal(+b: Bool,+x: Nat,+y: Nat) ->
  {Bool.and(Bool.not(b),Nat.is_eq(x,y)) == Nat.is_eq(B.push(b,x),Z.twice(y)) : Bool}:
  %low_bit(b,x) :
    {Bool.and(Bool.not(_),Nat.is_eq(x,y)) == Nat.is_eq(B.push(b,x),Z.twice(y)) : Bool}
  %rest(b,x) :
    {Bool.and(Bool.not(B.odd(B.push(b,x))),Nat.is_eq(_,y)) == Nat.is_eq(B.push(b,x),Z.twice(y)) : Bool}
  B.check_bit(False{},B.push(b,x),y)

def either_zero(+x: Nat,+sign: Nat) -> Bool:
  Bool.or(Nat.is_eq(x,0n),Nat.is_eq(x,sign))

def sign_only(b: Bool) -> {True{} == either_zero(B.push(b,0n),1n) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def distribute(+b: Bool,+x: Bool,+y: Bool) ->
  {Bool.and(Bool.not(b),Bool.or(x,y)) ==
   Bool.or(Bool.and(Bool.not(b),x),Bool.and(Bool.not(b),y)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sign_step(+b: Bool,+lo: Nat,+whole: Nat,+sign: Nat,
    ih: {Nat.is_eq(lo,0n) == either_zero(whole,sign) : Bool}) ->
  {Nat.is_eq(B.push(b,lo),0n) == either_zero(B.push(b,whole),Z.twice(sign)) : Bool}:
  +x = B.push(b,whole)
  +a = Bool.and(Bool.not(b),Nat.is_eq(whole,0n))
  %even_equal(b,lo,0n) : {_ == either_zero(x,Z.twice(sign)) : Bool}
  %even_equal(b,whole,0n) :
    {Bool.and(Bool.not(b),Nat.is_eq(lo,0n)) == Bool.or(_,Nat.is_eq(x,Z.twice(sign))) : Bool}
  %even_equal(b,whole,sign) :
    {Bool.and(Bool.not(b),Nat.is_eq(lo,0n)) == Bool.or(a,_) : Bool}
  %Equal.sym(Bool,Nat.is_eq(lo,0n),either_zero(whole,sign),ih) :
    {Bool.and(Bool.not(b),_) == Bool.or(a,Bool.and(Bool.not(b),Nat.is_eq(whole,sign))) : Bool}
  distribute(b,Nat.is_eq(whole,0n),Nat.is_eq(whole,sign))

# Ignoring the high sign bit accepts exactly the two zero encodings,
# including the sign-only pattern for negative zero.
law signed_zero:
  for +n: Nat
  for +x: Nat
  {Nat.is_eq(B.low(n,x),0n) ==
   Bool.or(Nat.is_eq(B.low(1n+n,x),0n),Nat.is_eq(B.low(1n+n,x),Z.weight(n))) : Bool}

def signed_zero(n,x):
  match n:
    case 0n:
      %B.low_step(0n,x) : {True{} == either_zero(_,1n) : Bool}
      sign_only(B.odd(x))
    case 1n+k:
      +k = k
      +x = x
      +lo = B.low(k,B.half(x))
      +all = B.low(1n+k,B.half(x))
      %B.low_step(k,x) : {Nat.is_eq(_,0n) == either_zero(B.low(2n+k,x),Z.weight(1n+k)) : Bool}
      %B.low_step(1n+k,x) : {Nat.is_eq(B.push(B.odd(x),lo),0n) == either_zero(_,Z.weight(1n+k)) : Bool}
      sign_step(B.odd(x),lo,all,Z.weight(k),signed_zero(k,B.half(x)))

# Sign extension preserves the low bits shared by an i32 row index
# and by the immediate groups of a signed constant.
def odd_offset(d: Nat, +x: Nat) ->
  {B.odd(Nat.add(Z.twice(d),x)) == B.odd(x) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+n:
      odd_offset(n,x)

def half_offset(+d: Nat, +x: Nat) ->
  {B.half(Nat.add(Z.twice(d),x)) == Nat.add(d,B.half(x)) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+n:
      %half_offset(n,x) : {1n+B.half(Nat.add(Z.twice(n),x)) == 1n+_ : Nat}
      {==}

def low_offset(+width: Nat, +extra: Nat, +x: Nat) ->
  {B.low(width,Nat.add(B.shift(width,extra),x)) == B.low(width,x) : Nat}:
  match width:
    case 0n:
      {==}
    case 1n+n:
      +d = B.shift(n,extra)
      +y = Nat.add(Z.twice(d),x)
      %B.low_step(n,y) : {_ == B.low(1n+n,x) : Nat}
      %B.low_step(n,x) : {B.push(B.odd(y),B.low(n,B.half(y))) == _ : Nat}
      %odd_offset(d,x) :
        {B.push(B.odd(y),B.low(n,B.half(y))) == B.push(_,B.low(n,B.half(x))) : Nat}
      %low_offset(n,extra,B.half(x)) :
        {B.push(B.odd(y),B.low(n,B.half(y))) == B.push(B.odd(y),_) : Nat}
      %half_offset(d,x) :
        {B.push(B.odd(y),B.low(n,B.half(y))) == B.push(B.odd(y),B.low(n,_)) : Nat}
      {==}

def low_fill(sign: Bool, +width: Nat, +extra: Nat, +x: Nat) ->
  {B.low(width,B.fill(sign,width,extra,x)) == B.low(width,x) : Nat}:
  match sign:
    case True{}:
      low_offset(width,Z.mask(extra),x)
    case False{}:
      {==}

# Any low part of a word survives an extension above that word.
def low_part(+n: Nat,+k: Nat,+extra: Nat,+sign: Bool,+x: Nat) ->
  {B.low(n,B.fill(sign,Nat.add(n,k),extra,x)) == B.low(n,x) : Nat}:
  +w = Nat.add(n,k)
  +v = B.fill(sign,w,extra,x)
  %lower(n,k,v) : {_ == B.low(n,x) : Nat}
  %lower(n,k,x) : {B.low(n,B.low(w,v)) == _ : Nat}
  %low_fill(sign,w,extra,x) : {B.low(n,B.low(w,v)) == B.low(n,_) : Nat}
  {==}
