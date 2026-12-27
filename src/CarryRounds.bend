import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S

# The carry has at least k trailing zero bits after k additions.
def Clear(k: Nat, +x: Nat) -> Type:
  match k:
    case 0n: Unit
    case 1n+n: {B.odd(x) == False{} : Bool} & Clear(n,B.half(x))

def empty(k: Nat) -> Clear(k,0n):
  match k:
    case 0n: Unit{}
    case 1n+n: ({==},empty(n))

def shifted(+k: Nat,+x: Nat,ok: Clear(k,x)) -> Clear(1n+k,Z.twice(x)):
  (B.even(x),%Equal.sym(Nat,B.half(Z.twice(x)),x,B.halve(x)) : Clear(k,_)
    ok)

# Narrowing keeps the low zeros and clears everything above the width.
def narrowed(k: Nat,width: Nat,+x: Nat,ok: Clear(k,x)) -> Clear(k,B.low(width,x)):
  match k width:
    case 0n _: Unit{}
    case 1n+ +n 0n: empty(1n+n)
    case 1n+ +n 1n+ +w:
      (even,more) = ok
      +tail = B.low(w,B.half(x))
      %B.low_step(w,x) : Clear(1n+n,_)
      %Equal.sym(Bool,B.odd(x),False{},even) : Clear(1n+n,B.push(_,tail))
      shifted(n,tail,narrowed(n,w,B.half(x),more))

def masked(k: Nat,width: Nat,+x: Nat,+y: Nat,ok: Clear(k,y)) -> Clear(k,B.masked(width,x,y)):
  match k width y:
    case 0n _ _: Unit{}
    case 1n+ +n 0n _: empty(1n+n)
    case 1n+ +n 1n+_ 0n: empty(1n+n)
    case 1n+ +n 1n+ +w 1n+ +j:
      (even,more) = ok
      +tail = B.masked(w,B.half(x),B.half(1n+j))
      %Equal.sym(Bool,B.odd(1n+j),False{},even) : Clear(1n+n,B.push(Bool.and(_,B.odd(x)),tail))
      shifted(n,tail,masked(n,w,B.half(x),B.half(1n+j),more))

def zero(k: Nat,+x: Nat,ok: Clear(k,x)) -> {B.low(k,x) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      (even,more) = ok
      %B.low_step(n,x) : {_ == 0n : Nat}
      %Equal.sym(Bool,B.odd(x),False{},even) : {B.push(_,B.low(n,B.half(x))) == 0n : Nat}
      %Equal.sym(Nat,B.low(n,B.half(x)),0n,zero(n,B.half(x),more)) : {Z.twice(_) == 0n : Nat}
      {==}

def step(x: Nat, y: Nat) -> Nat:
  Z.twice(B.masked(64n,x,y))

def keep(x: Nat,y: Nat) -> Nat:
  B.exclusive(64n,x,y)

def rounds(+width: Nat,n: Nat,+x: Nat,+y: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+j:
      +sum = B.exclusive(width,x,y)
      +carry = B.low(width,Z.twice(B.masked(width,x,y)))
      S.choose(S.bit(Nat.is_ne(y,0n)),rounds(width,j,sum,carry),S.word(x))

def run(n: Nat,x: Nat,y: Nat) -> S.Value:
  rounds(64n,n,x,y)

def moved(n: Nat,+k: Nat) -> {Nat.add(n,1n+k) == Nat.add(1n+n,k) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %moved(j,k) : {1n+Nat.add(j,1n+k) == 1n+_ : Nat}
      {==}
