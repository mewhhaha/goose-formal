import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

# The source reads the low bits in stack order. The list specification
# reads them in operand order.
def bit(+x: Bool,+y: Bool,+rest: List<&2,Bool>) ->
  {B.push(Bool.xor(y,x),B.value(rest)) == B.value(Bool.xor(x,y) <> rest) : Nat}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bits(n: Nat,+x: Nat,+y: Nat) ->
  {B.exclusive_bits(n,x,y) == B.value(B.xor(B.digits(n,x),B.digits(n,y))) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +xs = B.digits(k,B.half(x))
      +ys = B.digits(k,B.half(y))
      %Equal.sym(Nat,B.exclusive_bits(k,B.half(x),B.half(y)),B.value(B.xor(xs,ys)),
                 bits(k,B.half(x),B.half(y))) :
        {B.push(Bool.xor(B.odd(y),B.odd(x)),_) ==
         B.value(Bool.xor(B.odd(x),B.odd(y)) <> B.xor(xs,ys)) : Nat}
      bit(B.odd(x),B.odd(y),B.xor(xs,ys))

def decode(n: Nat,+x: Nat,+y: Nat) ->
  {B.exclusive(n,x,y) == B.value(B.xor(B.digits(n,x),B.digits(n,y))) : Nat}:
  match y:
    case 0n: bits(n,x,0n)
    case 1n+j: bits(n,x,1n+j)

def same(+xs: List<&2,Bool>) -> {B.value(B.xor(xs,xs)) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case False{} <> +tail:
      %same(tail) : {Z.twice(B.value(B.xor(tail,tail))) == Z.twice(_) : Nat}
      {==}
    case True{} <> +tail:
      %same(tail) : {Z.twice(B.value(B.xor(tail,tail))) == Z.twice(_) : Nat}
      {==}

def L.value(a,b):
  +a = a
  +b = b
  %decode(16n,a,b) : {S.word(B.exclusive(16n,a,b)) == S.word(_) : S.Value}
  {==}

def L.cancel(a):
  +a = a
  %same(B.digits(16n,a)) : {S.word(B.exclusive(16n,a,a)) == S.word(_) : S.Value}
  L.value(a,a)

def Safety.total(a,b):
  (S.Word{B.exclusive(16n,a,b)},{==})
