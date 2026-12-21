import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Mask.bend as M
import ./MaskPacking.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Trailing.bend as T

# Unsigned word AND (-1 << k), with the shift truncated to w bits.
def clear(+w: Nat,k: Nat,x: Nat) -> Nat:
  B.masked(w,x,B.low(w,B.shift(k,Z.mask(w))))

def tail(w: Nat,k: Nat,x: Nat) -> List<&2,Bool>:
  B.skip(k,B.digits(w,x))

def kept(w: Nat,+k: Nat,x: Nat) -> List<&2,Bool>:
  B.zeros(k,tail(w,k,x))

# First split the width into k low zeros and n high ones. At k = 0
# the AND preserves the whole low word. Each step clears just one bit.
def select(+k: Nat,+n: Nat,+x: Nat) ->
  {B.value(B.intersect(B.digits(Nat.add(k,n),x),B.digits(Nat.add(k,n),B.shift(k,Z.mask(n))))) ==
   B.value(kept(Nat.add(k,n),k,x)) : Nat}:
  match k:
    case 0n:
      %B.and_digits(n,x,Z.mask(n)) : {_ == B.low(n,x) : Nat}
      %A.right_zero(n) : {B.masked(_,x,Z.mask(n)) == B.low(n,x) : Nat}
      M.low_mask(n,0n,x)
    case 1n++i:
      +w = Nat.add(i,n)
      +m = B.shift(i,Z.mask(n))
      +xs = B.digits(w,B.half(x))
      +lhs = B.value(B.intersect(B.digits(1n+w,x),B.digits(1n+w,Z.twice(m))))
      %select(i,n,B.half(x)) : {lhs == Z.twice(_) : Nat}
      %B.halve(m) : {lhs == Z.twice(B.value(B.intersect(xs,B.digits(w,_)))) : Nat}
      %B.even(m) :
        {lhs == B.value(Bool.and(_,B.odd(x)) <> B.intersect(xs,B.digits(w,B.half(Z.twice(m))))) : Nat}
      {==}

def selected(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w) & Z.Below(k,w)) ->
  {clear(w,k,x) == B.value(kept(w,k,x)) : Nat}:
  (p,q) = fit
  +n = Nat.sub(w,k)
  +m = B.shift(k,Z.mask(n))
  %Equal.sym(Nat,B.low(w,B.shift(k,Z.mask(w))),m,T.high_bits(w,k,p)) :
    {B.masked(w,x,_) == B.value(kept(w,k,x)) : Nat}
  %O.restore(w,k,A.weaken(k,w,q)) :
    {B.masked(_,x,m) == B.value(kept(_,k,x)) : Nat}
  +d = Nat.add(k,n)
  %select(k,n,x) : {B.masked(d,x,m) == _ : Nat}
  B.and_digits(d,x,m)

def value(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w)) ->
  {clear(w,k,x) == B.value(kept(w,k,x)) : Nat}:
  selected(w,k,x,C.twice(k,w,fit))

def width(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w)) ->
  {B.width(kept(w,k,x)) == w : Nat}:
  match w k:
    case 0n _:
      Empty.absurd({B.width(kept(0n,k,x)) == 0n : Nat},B.impossible(k,fit))
    case 1n++n 0n: B.size(1n+n,x)
    case 1n++n 1n++i:
      %width(n,i,B.half(x),fit) : {1n+B.width(kept(n,i,B.half(x))) == 1n+_ : Nat}
      {==}

def packed(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w) & Z.Below(k,w)) ->
  {B.digits(w,clear(w,k,x)) == B.zeros(k,tail(w,k,x)) : List<&2,Bool>}:
  (p,q) = fit
  +xs = kept(w,k,x)
  %Equal.sym(Nat,clear(w,k,x),B.value(xs),value(w,k,x,p)) : {B.digits(w,_) == xs : List<&2,Bool>}
  %width(w,k,x,q) : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
  P.digits_value(xs)

def bits(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w)) ->
  {B.digits(w,clear(w,k,x)) == B.zeros(k,tail(w,k,x)) : List<&2,Bool>}:
  packed(w,k,x,C.twice(k,w,fit))

def offset(+k: Nat,+xs: List<&2,Bool>) ->
  {T.first(B.zeros(k,xs)) == Nat.add(k,T.first(xs)) : Nat}:
  match k:
    case 0n: {==}
    case 1n++i:
      %offset(i,xs) : {1n+T.first(B.zeros(i,xs)) == 1n+_ : Nat}
      {==}

def first(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w)) ->
  {S.trailing(w,clear(w,k,x)) == Nat.add(k,T.first(tail(w,k,x))) : Nat}:
  +y = clear(w,k,x)
  %offset(k,tail(w,k,x)) : {S.trailing(w,y) == _ : Nat}
  %bits(w,k,x,fit) : {S.trailing(w,y) == T.first(_) : Nat}
  T.scan(w,y)

# The guard in both scans tests for zero, not for a specific bit.
def zero_twice(+v: Nat) -> {Nat.is_eq(Z.twice(v),0n) == Nat.is_eq(v,0n) : Bool}:
  match v:
    case 0n: {==}
    case 1n+n: {==}

def zero(+xs: List<&2,Bool>) ->
  {Nat.is_eq(B.value(xs),0n) == B.uniform(False{},xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case True{} <> rest: {==}
    case False{} <> +rest:
      %zero(rest) : {Nat.is_eq(Z.twice(B.value(rest)),0n) == _ : Bool}
      zero_twice(B.value(rest))

def skip_zeros(k: Nat,+xs: List<&2,Bool>) ->
  {B.uniform(False{},B.zeros(k,xs)) == B.uniform(False{},xs) : Bool}:
  match k:
    case 0n: {==}
    case 1n+i: skip_zeros(i,xs)

def empty(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w)) ->
  {Nat.is_eq(clear(w,k,x),0n) == B.uniform(False{},tail(w,k,x)) : Bool}:
  +xs = kept(w,k,x)
  %skip_zeros(k,tail(w,k,x)) : {Nat.is_eq(clear(w,k,x),0n) == _ : Bool}
  %zero(xs) : {Nat.is_eq(clear(w,k,x),0n) == _ : Bool}
  %value(w,k,x,fit) : {Nat.is_eq(clear(w,k,x),0n) == Nat.is_eq(_,0n) : Bool}
  {==}

# A successful scan points at a set bit. Every earlier bit is clear.
def hit(+xs: List<&2,Bool>) ->
  {B.at(T.first(xs),xs) == Bool.not(B.uniform(False{},xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case True{} <> rest: {==}
    case False{} <> +rest: hit(rest)

def before(+i: Nat,+xs: List<&2,Bool>,lt: Z.Below(i,T.first(xs))) ->
  {B.at(i,xs) == False{} : Bool}:
  match i xs:
    case _ Nil{}: {==}
    case 0n True{} <> rest:
      match lt:
    case 1n+j True{} <> rest:
      match lt:
    case 0n False{} <> rest: {==}
    case 1n++j False{} <> +rest: before(j,rest,lt)

def in_range(+xs: List<&2,Bool>,ok: {B.uniform(False{},xs) == False{} : Bool}) ->
  Z.Below(T.first(xs),B.width(xs)):
  match xs:
    case Nil{}:
      %ok : A.Truth(_)
      Unit{}
    case True{} <> rest: Unit{}
    case False{} <> +rest: in_range(rest,ok)

def bound(+w: Nat,+x: Nat,fit: Z.Below(x,Z.weight(w)),nonzero: {Nat.is_eq(x,0n) == False{} : Bool}) ->
  Z.Below(S.trailing(w,x),w):
  +xs = B.digits(w,x)
  %Equal.sym(Nat,S.trailing(w,x),T.first(xs),T.scan(w,x)) : Z.Below(_,w)
  %B.size(w,x) : Z.Below(T.first(xs),_)
  in_range(xs,
    %zero(xs) : {_ == False{} : Bool}
    %Equal.sym(Nat,B.value(xs),x,B.recover(w,x,fit)) : {Nat.is_eq(_,0n) == False{} : Bool}
    nonzero)

def fits(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w) & Z.Below(k,w)) ->
  Z.Below(clear(w,k,x),Z.weight(w)):
  (p,q) = fit
  +xs = kept(w,k,x)
  %Equal.sym(Nat,clear(w,k,x),B.value(xs),value(w,k,x,p)) : Z.Below(_,Z.weight(w))
  %width(w,k,x,q) : Z.Below(B.value(xs),Z.weight(_))
  B.bounded(xs)

def masked_bound(+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(k,w),
                 nonzero: {Nat.is_eq(clear(w,k,x),0n) == False{} : Bool}) ->
  Z.Below(S.trailing(w,clear(w,k,x)),w):
  bound(w,clear(w,k,x),fits(w,k,x,C.twice(k,w,fit)),nonzero)

def suffix(+w: Nat,+k: Nat,+x: Nat,+m: Nat,fit: Z.Below(k,w),
           mask: {B.shift(k,Z.mask(Nat.sub(w,k))) == m : Nat}) ->
  {B.masked(w,x,m) == clear(w,k,x) : Nat}:
  %mask : {B.masked(w,x,_) == clear(w,k,x) : Nat}
  %T.high_bits(w,k,fit) : {B.masked(w,x,_) == clear(w,k,x) : Nat}
  {==}

def same(+k: Nat,+n: Nat,same: {n == k : Nat}) ->
  {B.shift(k,Z.mask(Nat.sub(64n,k))) == B.boundary(True{},n) : Nat}:
  %Equal.sym(Nat,n,k,same) : {B.shift(k,Z.mask(Nat.sub(64n,k))) == B.boundary(True{},_) : Nat}
  {==}

# The source shifts the compact all-ones literal by i & 63. Wasm
# additionally extracts six bits from this count before shifting.
def source(+i: Nat,+x: Nat) ->
  {B.masked(64n,x,B.boundary(True{},B.masked(64n,i,63n))) == clear(64n,B.low(6n,i),x) : Nat}:
  +k = B.low(6n,i)
  +n = B.masked(64n,i,63n)
  suffix(64n,k,x,B.boundary(True{},n),B.low_fits(6n,i),same(k,n,M.low_mask(6n,58n,i)))

def count(+i: Nat) -> {B.low(6n,B.masked(64n,i,63n)) == B.low(6n,i) : Nat}:
  +k = B.low(6n,i)
  %Equal.sym(Nat,B.masked(64n,i,63n),k,M.low_mask(6n,58n,i)) : {B.low(6n,_) == k : Nat}
  B.recover(6n,k,B.low_fits(6n,i))

def machine(+i: Nat,+x: Nat) ->
  {B.masked(64n,x,B.boundary(True{},B.low(6n,B.masked(64n,i,63n)))) == clear(64n,B.low(6n,i),x) : Nat}:
  +k = B.low(6n,i)
  +n = B.low(6n,B.masked(64n,i,63n))
  suffix(64n,k,x,B.boundary(True{},n),B.low_fits(6n,i),same(k,n,count(i)))
