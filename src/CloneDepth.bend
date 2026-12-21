import Base
import ./Complement.bend as C
import ./Arithmetic.bend as D
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# Depth is a signed i64. Negative inputs, including -1 followed by 0,
# stay on the ordinary recursive path until a signed comparison cuts it.
def cut(d: Nat) -> Bool:
  Cmp.is_gt(Z.compare(d,64n))

def next(d: Nat) -> Nat:
  S.sum(64n,d,1n)

def safe(d: Nat) -> Bool:
  S.safe(S.Plus{},63n,d,1n)

def bounded_at(+k: Nat,+d: Nat) -> Z.Below(S.sum(k,d,1n),Z.weight(k)):
  %Equal.sym(Nat,S.sum(k,d,1n),Nat.mod(Nat.add(d,1n),Z.weight(k)),D.addition(k,d,1n)) :
    Z.Below(_,Z.weight(k))
  R.fits(Z.mask(k),Nat.add(d,1n))

def bounded(+d: Nat) -> Z.Below(S.sum(64n,d,1n),Z.weight(64n)):
  bounded_at(64n,d)

def closed(c: Cmp,p: {Cmp.is_gt(c) == False{} : Bool}) -> A.Truth(Cmp.is_le(c)):
  match c:
    case LT{}: Unit{}
    case EQ{}: Unit{}
    case GT{}: %p : A.Truth(_) Unit{}

# Translating signed values to ranks puts the upper bound at H+64.
# Work at a symbolic width so the sign weight stays compact.
def room(+k: Nat,+limit: Nat,small: Z.Below(limit,Z.weight(k)),
         fit: Z.Below(1n+limit,Z.weight(k))) ->
  Z.Below(1n+S.rank(k,limit),Z.weight(1n+k)):
  +h = Z.weight(k)
  %Equal.sym(Nat,S.rank(k,limit),Nat.add(h,limit),P.rank(k,limit,small)) :
    Z.Below(1n+_,Z.weight(1n+k))
  %O.halves(k) : Z.Below(1n+Nat.add(h,limit),_)
  %A.right_succ(h,limit) : Z.Below(_,Nat.add(h,h))
  A.offset_below(h,1n+limit,h,fit)

def space(+k: Nat,+x: Nat,+limit: Nat,
          word: Z.Below(x,Z.weight(1n+k)),other: Z.Below(limit,Z.weight(1n+k)),
          ok: {Cmp.is_gt(O.order(k,x,limit)) == False{} : Bool},
          fit: Z.Below(1n+S.rank(k,limit),Z.weight(1n+k))) ->
  Z.Below(1n+S.rank(k,x),Z.weight(1n+k)):
  +l = S.rank(k,x)
  +r = S.rank(k,limit)
  T.grow(1n+l,2n+r,Z.weight(1n+k),
    M.at_most(l,r,%Equal.sym(Cmp,Nat.cmp(l,r),O.order(k,x,limit),O.ordered(k,x,limit,word,other)) :
      A.Truth(Cmp.is_le(_))
    closed(O.order(k,x,limit),ok)),fit)

def equation(+k: Nat,+x: Nat,one: Z.Below(1n,Z.weight(k))) ->
  {Nat.add(Z.weight(k),1n+x) == Nat.add(x,S.rank(k,1n)) : Nat}:
  +h = Z.weight(k)
  %Equal.sym(Nat,S.rank(k,1n),Nat.add(h,1n),P.rank(k,1n,one)) : {Nat.add(h,1n+x) == Nat.add(x,_) : Nat}
  %A.swap(x,1n) : {Nat.add(h,_) == Nat.add(x,Nat.add(h,1n)) : Nat}
  M.swap_middle(h,x,1n)

def checked(+k: Nat,+d: Nat,+limit: Nat,fit: Z.Below(d,Z.weight(1n+k)) & Z.Below(d,Z.weight(1n+k)),
            open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool},
            other: Z.Below(limit,Z.weight(1n+k)),one: Z.Below(1n,Z.weight(k)),
            bound: Z.Below(1n+S.rank(k,limit),Z.weight(1n+k))) ->
  {S.safe(S.Plus{},k,d,1n) == True{} : Bool}:
  (v,w) = fit
  +r = S.rank(k,d)
  %M.correct(S.Plus{},k,d,1n,v) : {_ == True{} : Bool}
  M.complete(S.Plus{},k,r,S.rank(k,1n),1n+r,
    space(k,d,limit,w,other,open,bound),equation(k,r,one))

def valid_at(+k: Nat,+d: Nat,+limit: Nat,fit: Z.Below(d,Z.weight(1n+k)),
             open: {Cmp.is_gt(O.order(k,d,limit)) == False{} : Bool},
             small: Z.Below(limit,Z.weight(k)) & Z.Below(limit,Z.weight(k)),one: Z.Below(1n,Z.weight(k)),
             bound: Z.Below(1n+limit,Z.weight(k))) ->
  {S.safe(S.Plus{},k,d,1n) == True{} : Bool}:
  (v,w) = small
  checked(k,d,limit,C.twice(d,Z.weight(1n+k),fit),open,P.extend(k,limit,v),one,room(k,limit,w,bound))

def valid(+d: Nat,fit: Z.Below(d,Z.weight(64n)),open: {cut(d) == False{} : Bool}) ->
  {safe(d) == True{} : Bool}:
  valid_at(63n,d,64n,fit,open,(P.widen(56n,7n,64n,Unit{}),P.widen(56n,7n,64n,Unit{})),P.widen(56n,7n,1n,Unit{}),P.widen(56n,7n,65n,Unit{}))

def increment(+p: S.Policy,+d: Nat,fit: Z.Below(d,Z.weight(64n)),open: {cut(d) == False{} : Bool}) ->
  {S.calculate_at(63n,S.Plus{},False{},p,S.word(d),S.word(1n)) == S.word(next(d)) : S.Value}:
  match p:
    case S.Modulo{m}: {==}
    case S.Exact{}:
      %Equal.sym(Bool,safe(d),True{},valid(d,fit,open)) : {S.checked(_,next(d)) == S.word(next(d)) : S.Value}
      {==}
