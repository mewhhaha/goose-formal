import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Bounds.bend as A

# Work over the encoded bits. Expanding the corresponding unary
# natural before comparing it to the sign weight is unnecessary.
def fit(+g: List<&2,Nat>,w: {B.width(B.expand(g,64n)) == 64n : Nat}) ->
  Z.Below(B.value(B.expand(g,64n)),Z.weight(64n)):
  %w : Z.Below(B.value(B.expand(g,64n)),Z.weight(_))
  B.bounded(B.expand(g,64n))

def nonnegative(x: Nat) -> A.Truth(Nat.is_ge(x,0n)):
  match x:
    case 0n: Unit{}
    case 1n+n: Unit{}

def double(+x: Nat,+y: Nat,+b: Bool,ok: A.Truth(Nat.is_ge(x,y))) ->
  A.Truth(Nat.is_ge(B.push(b,x),Z.twice(y))):
  match x y:
    case n 0n: nonnegative(B.push(b,n))
    case 0n 1n+j: match ok:
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,B.push(b,1n+i),2n+B.push(b,i),B.push_step(b,i)) :
        A.Truth(Nat.is_ge(_,Z.twice(1n+j)))
      double(i,j,b,ok)

# A set bit at k contributes at least 2^k regardless of the low bits.
def above(+k: Nat,+bits: List<&2,Bool>,tag: A.Truth(B.at(k,bits))) ->
  A.Truth(Nat.is_ge(B.value(bits),Z.weight(k))):
  match k bits:
    case _ Nil{}: match tag:
    case 0n False{} <> xs: match tag:
    case 0n True{} <> xs: nonnegative(Z.twice(B.value(xs)))
    case 1n+ +n False{} <> +xs:
      double(B.value(xs),Z.weight(n),False{},above(n,xs,tag))
    case 1n+ +n True{} <> +xs:
      double(B.value(xs),Z.weight(n),True{},above(n,xs,tag))

def yes(+b: Bool,proof: A.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match proof:

def high(+g: List<&2,Nat>,tag: A.Truth(B.at(63n,B.expand(g,64n)))) ->
  {Z.high(63n,B.value(B.expand(g,64n))) == True{} : Bool}:
  +bits = B.expand(g,64n)
  %Equal.sym(Bool,Z.high(63n,B.value(bits)),Nat.is_ge(B.value(bits),Z.weight(63n)),
             Z.sign_threshold(63n,B.value(bits))) : {_ == True{} : Bool}
  yes(Nat.is_ge(B.value(bits),Z.weight(63n)),above(63n,bits,tag))
