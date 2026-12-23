import Base
import ./Arithmetic.bend as D
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Positive.bend as P
import ./Recursion.bend as Rec
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# Facts about a number that a loop takes one from in some of its rounds. The
# number may become negative. Its distance to the least signed word is never
# below the rounds that are left, so no step can overflow.
def room(+n: Nat, +x: Nat) -> Bool:
  Bool.and(Nat.is_le(n,S.rank(63n,x)),Nat.is_lt(x,Z.weight(64n)))

# Facts about an index that falls by one in every round and starts at the end
# of a table. It is below the rounds that are left, or negative already.
def falling(+n: Nat, +x: Nat, +size: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +r: Bool.and(Nat.is_le(r,size),Bool.or(Z.high(63n,x),Nat.is_le(x,r)))

def both(p: Bool, q: Bool, ok: Rec.Yes(Bool.and(p,q))) -> Rec.Yes(p) & Rec.Yes(q):
  match p:
    case True{}: ({==},ok)
    case False{}: Empty.absurd(Rec.Yes(False{}) & Rec.Yes(q),Rec.never(ok))

def join(p: Bool, q: Bool, a: Rec.Yes(p), b: Rec.Yes(q)) -> Rec.Yes(Bool.and(p,q)):
  match p:
    case True{}: b
    case False{}: a

def below(x: Nat, y: Nat, ok: Rec.Yes(Nat.is_lt(x,y))) -> Z.Below(x,y):
  match x y:
    case 0n 0n: Rec.never(ok)
    case 1n+i 0n: Rec.never(ok)
    case 0n 1n+j: Unit{}
    case 1n+i 1n+j: below(i,j,ok)

def most(+x: Nat, +y: Nat, ok: Rec.Yes(Nat.is_le(x,y))) -> Z.Below(x,1n+y):
  below(x,1n+y,%Equal.sym(Bool,Nat.is_lt(x,1n+y),Nat.is_le(x,y),Z.closed(x,y)) : Rec.Yes(_) ok)

def least(+x: Nat, +y: Nat, fit: Z.Below(x,1n+y)) -> Rec.Yes(Nat.is_le(x,y)):
  T.le(x,y,fit)

def move(h: Nat, +w: Nat) -> {Nat.add(Nat.add(h,1n),w) == Nat.add(h,1n+w) : Nat}:
  match h:
    case 0n: {==}
    case 1n+i: %move(i,w) : {1n+Nat.add(Nat.add(i,1n),w) == 1n+_ : Nat} {==}

# With w the rank of the result, one more than w is the rank of x.
def equation(+k: Nat, +x: Nat, +w: Nat, one: Z.Below(1n,Z.weight(k)), eq: {1n+w == S.rank(k,x) : Nat}) ->
  M.Equation(S.Minus{},k,S.rank(k,x),S.rank(k,1n),w):
  +h = Z.weight(k)
  %eq : {Nat.add(S.rank(k,1n),w) == Nat.add(_,h) : Nat}
  %Equal.sym(Nat,S.rank(k,1n),Nat.add(h,1n),P.rank(k,1n,one)) : {Nat.add(_,w) == Nat.add(1n+w,h) : Nat}
  %A.swap(h,1n+w) : {Nat.add(Nat.add(h,1n),w) == _ : Nat}
  move(h,w)

def exact_in(+k: Nat, +x: Nat, +w: Nat, one: Z.Below(1n,Z.weight(k)), +eq: {1n+w == S.rank(k,x) : Nat},
             a: Z.Below(x,Z.weight(1n+k)), b: Z.Below(x,Z.weight(1n+k))) -> Rec.Yes(S.safe(S.Minus{},k,x,1n)):
  %M.correct(S.Minus{},k,x,1n,a) : Rec.Yes(_)
  M.complete(S.Minus{},k,S.rank(k,x),S.rank(k,1n),w,
    B.lower(w,Z.weight(1n+k),%Equal.sym(Nat,1n+w,S.rank(k,x),eq) : Z.Below(_,Z.weight(1n+k)) O.fits(k,x,b)),
    equation(k,x,w,one,eq))
