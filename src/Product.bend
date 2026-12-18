import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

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
