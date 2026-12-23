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
# 2^63 - 1 while the negative range includes -2^63.
def range(bits: Nat,negative: Bool,n: Nat) -> Bool:
  match negative:
    case True{}: Bool.not(Nat.is_ge(n,1n+Z.weight(bits)))
    case False{}: Bool.not(Nat.is_ge(n,Z.weight(bits)))

def exact(+x: Nat,+y: Nat) -> Bool:
  +a = Z.high(63n,x)
  +b = Z.high(63n,y)
  range(63n,Bool.xor(a,b),Nat.mul(S.absolute(a,x),S.absolute(b,y)))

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

def times_zero(n: Nat) -> {Nat.mul(n,0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+i: times_zero(i)

def same_left(+width: Nat,+x: Nat,+w: Nat,+v: Nat,p: {v == w : Nat}) ->
  {S.product_fits(v,x) == S.product_fits(w,x) : Bool} &
  {S.multiply(width,v,x) == S.multiply(width,w,x) : Nat}:
  %p : {S.product_fits(v,x) == S.product_fits(_,x) : Bool} &
       {S.multiply(width,v,x) == S.multiply(width,_,x) : Nat}
  ({==},{==})

def zero_left(+width: Nat,+k: Nat) -> {0n == S.multiply(width,Z.weight(k),0n) : Nat}:
  %Equal.sym(Nat,S.multiply(width,Z.weight(k),0n),Nat.mod(Nat.mul(Z.weight(k),0n),Z.weight(width)),H.product(width,Z.weight(k),0n)) :
    {0n == _ : Nat}
  %Equal.sym(Nat,Nat.mul(Z.weight(k),0n),0n,times_zero(Z.weight(k))) :
    {0n == Nat.mod(_,Z.weight(width)) : Nat}
  {==}

def left_factor(+width: Nat,+x: Nat,+bits: Nat) ->
  {S.product_fits(S.factor(x,bits),x) == S.product_fits(Z.weight(bits),x) : Bool} &
  {S.multiply(width,S.factor(x,bits),x) == S.multiply(width,Z.weight(bits),x) : Nat}:
  match x:
    case 0n: ({==},zero_left(width,bits))
    case 1n++i: same_left(width,1n+i,Z.weight(bits),S.factor(1n+i,bits),{==})

def fits(+x: Nat,+y: Nat) -> {S.product_fits(x,y) == exact(x,y) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n++j: zero(63n,Bool.xor(False{},Z.high(63n,1n+j)))
    case 1n++i 0n:
      +left = Z.high(63n,1n+i)
      +sign = Bool.xor(left,False{})
      %Equal.sym(Nat,Nat.mul(S.absolute(left,1n+i),0n),0n,times_zero(S.absolute(left,1n+i))) :
        {True{} == range(63n,sign,_) : Bool}
      zero(63n,sign)
    case 1n++i 1n++j:
      +left = Z.high(63n,1n+i)
      +right = Z.high(63n,1n+j)
      bound(Bool.xor(left,right),Nat.mul(S.absolute(left,1n+i),S.absolute(right,1n+j)))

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
