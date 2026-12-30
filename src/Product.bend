import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Quotient.bend as Q
import ./Shift.bend as Left
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def same_factor(+x: Nat,+w: Nat,+v: Nat,p: {v == w : Nat}) ->
  {S.product_fits(x,v) == S.product_fits(x,w) : Bool} &
  {S.multiply(64n,x,v) == S.multiply(64n,x,w) : Nat}:
  %p : {S.product_fits(x,v) == S.product_fits(x,_) : Bool} &
       {S.multiply(64n,x,v) == S.multiply(64n,x,_) : Nat}
  ({==},{==})

def factor(+x: Nat,+bits: Nat) ->
  {S.product_fits(x,S.factor(x,bits)) == S.product_fits(x,Z.weight(bits)) : Bool} &
  {S.multiply(64n,x,S.factor(x,bits)) == S.multiply(64n,x,Z.weight(bits)) : Nat}:
  match x:
    case 0n: ({==},{==})
    case 1n++i: same_factor(1n+i,Z.weight(bits),S.factor(1n+i,bits),{==})

# A checked large literal on the right has the same value and overflow
# check as the ordinary signed product, for both evaluation policies.
def literal(+check: Bool, +policy: S.Policy, x: Nat, +bits: List<&2,Bool>) ->
  {S.binary(S.SignedMul{check},policy,S.word(x),S.Good{S.Flags{bits}}) ==
   S.binary(S.SignedMul{check},policy,S.word(x),S.word(B.value(bits))) : S.Value}:
  match x:
    case 0n: {==}
    case 1n+i: {==}

# A left shift is a product by a power of two with the high bits
# discarded. For Wasm i64.shl the exponent is the low six count bits.
law shifted:
  for +n: Nat
  for +k: Nat
  for +x: Nat
  {S.multiply(n,x,Z.weight(k)) == B.low(n,B.shift(k,x)) : Nat}

def shifted(n,k,x):
  +n = n
  +k = k
  +x = x
  %Equal.sym(Nat,S.multiply(n,x,Z.weight(k)),Nat.mod(Nat.mul(x,Z.weight(k)),Z.weight(n)),H.product(n,x,Z.weight(k))) :
    {_ == B.low(n,B.shift(k,x)) : Nat}
  %Q.product(k,x) : {Nat.mod(_,Z.weight(n)) == B.low(n,B.shift(k,x)) : Nat}
  Left.low(n,B.shift(k,x))

def residue(+x: Nat,+k: Nat,p:
    {S.product_fits(x,S.factor(x,k)) == S.product_fits(x,Z.weight(k)) : Bool} &
    {S.multiply(64n,x,S.factor(x,k)) == S.multiply(64n,x,Z.weight(k)) : Nat}) ->
  {S.multiply(64n,x,S.factor(x,k)) == S.multiply(64n,x,Z.weight(k)) : Nat}:
  (_,value) = p
  value

def shifted_factor(+x: Nat,+count: Nat) ->
  {S.multiply(64n,x,S.factor(x,B.low(6n,count))) == B.low(64n,B.shift(B.low(6n,count),x)) : Nat}:
  +k = B.low(6n,count)
  Equal.trans(Nat,S.multiply(64n,x,S.factor(x,k)),S.multiply(64n,x,Z.weight(k)),B.low(64n,B.shift(k,x)),
    residue(x,k,factor(x,k)),shifted(64n,k,x))

# The exact product is +n or -n. The nonnegative range ends at
# 2^bits - 1 while the negative range includes -2^bits.
def range(bits: Nat,negative: Bool,n: Nat) -> Bool:
  match negative:
    case True{}: Bool.not(Nat.is_ge(n,1n+Z.weight(bits)))
    case False{}: Bool.not(Nat.is_ge(n,Z.weight(bits)))

def exact_at(+k: Nat,+x: Nat,+y: Nat) -> Bool:
  +a = Z.high(k,x)
  +b = Z.high(k,y)
  range(k,Bool.xor(a,b),Nat.mul(S.absolute_at(k,a,x),S.absolute_at(k,b,y)))

def exact(x: Nat,y: Nat) -> Bool:
  exact_at(63n,x,y)

def same(n: Nat) -> {Nat.sub(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+i: {==}

def check(+bits: Nat,+neg: Bool,+n: Nat) ->
  {S.product_limit(bits,neg,n) == range(bits,neg,n) : Bool}:
  match neg n:
    case True{} 0n:
      %Equal.sym(Bool,Z.high(bits,0n),Nat.is_ge(0n,Z.weight(bits)),Z.sign_threshold(bits,0n)) :
        {Bool.not(_) == range(bits,True{},0n) : Bool}
      {==}
    case True{} 1n++i:
      %Equal.sym(Nat,Nat.sub(i,0n),i,same(i)) :
        {Bool.not(Z.high(bits,_)) == range(bits,True{},1n+i) : Bool}
      %Equal.sym(Bool,Z.high(bits,i),Nat.is_ge(i,Z.weight(bits)),Z.sign_threshold(bits,i)) :
        {Bool.not(_) == range(bits,True{},1n+i) : Bool}
      {==}
    case False{} +v:
      %Equal.sym(Bool,Z.high(bits,v),Nat.is_ge(v,Z.weight(bits)),Z.sign_threshold(bits,v)) :
        {Bool.not(_) == range(bits,False{},v) : Bool}
      {==}

def bound(neg: Bool,n: Nat) ->
  {S.product_bound(neg,n) == range(63n,neg,n) : Bool}:
  check(63n,neg,n)

def zero(bits: Nat,sign: Bool) -> {True{} == range(bits,sign,0n) : Bool}:
  match sign:
    case True{}: {==}
    case False{}: {==}

def same_left(+width: Nat,+x: Nat,+w: Nat,+v: Nat,p: {v == w : Nat}) ->
  {S.product_fits(v,x) == S.product_fits(w,x) : Bool} &
  {S.multiply(width,v,x) == S.multiply(width,w,x) : Nat}:
  %p : {S.product_fits(v,x) == S.product_fits(_,x) : Bool} &
       {S.multiply(width,v,x) == S.multiply(width,_,x) : Nat}
  ({==},{==})

def zero_left(+width: Nat,+k: Nat) -> {0n == S.multiply(width,Z.weight(k),0n) : Nat}:
  {==}

def left_factor(+width: Nat,+x: Nat,+bits: Nat) ->
  {S.product_fits(S.factor(x,bits),x) == S.product_fits(Z.weight(bits),x) : Bool} &
  {S.multiply(width,S.factor(x,bits),x) == S.multiply(width,Z.weight(bits),x) : Nat}:
  match x:
    case 0n: ({==},zero_left(width,bits))
    case 1n++i: same_left(width,1n+i,Z.weight(bits),S.factor(1n+i,bits),{==})

def magnitude_zero(k: Nat) -> {S.absolute_at(k,Z.high(k,0n),0n) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+i: {==}

def fits_at(+k: Nat,+x: Nat,+y: Nat) -> {S.product_fits_at(k,x,y) == exact_at(k,x,y) : Bool}:
  match x y:
    case 0n +j:
      +right = Z.high(k,j)
      +sign = Bool.xor(Z.high(k,0n),right)
      %Equal.sym(Nat,S.absolute_at(k,Z.high(k,0n),0n),0n,magnitude_zero(k)) :
        {True{} == range(k,sign,Nat.mul(_,S.absolute_at(k,right,j))) : Bool}
      zero(k,sign)
    case 1n++i 0n:
      +left = Z.high(k,1n+i)
      +sign = Bool.xor(left,Z.high(k,0n))
      +v = S.absolute_at(k,left,1n+i)
      %Equal.sym(Nat,S.absolute_at(k,Z.high(k,0n),0n),0n,magnitude_zero(k)) :
        {True{} == range(k,sign,Nat.mul(v,_)) : Bool}
      %Equal.sym(Nat,Nat.mul(v,0n),0n,H.times_zero(v)) :
        {True{} == range(k,sign,_) : Bool}
      zero(k,sign)
    case 1n++i 1n++j:
      +left = Z.high(k,1n+i)
      +right = Z.high(k,1n+j)
      check(k,Bool.xor(left,right),Nat.mul(S.absolute_at(k,left,1n+i),S.absolute_at(k,right,1n+j)))

def fits(+x: Nat,+y: Nat) -> {S.product_fits(x,y) == exact(x,y) : Bool}:
  fits_at(63n,x,y)

# The compiler uses a checked multiply and add to build a hash key
# or a stamp. Check the second operation only when the first succeeds.
def input(+fits: Bool,v: Nat,b: Nat) -> S.Value:
  S.choose(S.bit(fits),S.calculate(S.Plus{},True{},S.Exact{},S.checked(fits,v),S.word(b)),S.bit(False{}))

def term(fits: Bool,v: Nat,b: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.checked(fits,v),S.word(b))

def admitted(test: Bool,+x: Nat,ok: T.Active(S.bit(test))) ->
  {S.checked(test,x) == S.word(x) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: match ok:

def combine(+fits: Bool,+v: Nat,+b: Nat,ok: T.Active(input(fits,v,b))) ->
  {term(fits,v,b) == S.word(S.sum(64n,v,b)) : S.Value}:
  match fits:
    case False{}: match ok:
    case True{}: admitted(S.safe(S.Plus{},63n,v,b),S.sum(64n,v,b),ok)

def affine(+fits: Bool,+v: Nat,+b: Nat,ok: {input(fits,v,b) == S.bit(True{}) : S.Value}) ->
  {term(fits,v,b) == S.word(S.sum(64n,v,b)) : S.Value}:
  combine(fits,v,b,T.yes(input(fits,v,b),ok))
