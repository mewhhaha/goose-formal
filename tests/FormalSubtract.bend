import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./Threshold.bend as T
import ./SignedMath.bend as M
import ./Complement.bend as C

# A negative word has unsigned pattern in [h,2h), so its rank is below h.
def high(+k: Nat,+x: Nat,sign: {Z.high(k,x) == True{} : Bool}) ->
  Z.Below(Z.weight(k),1n+x):
  %sign : O.Half(_,Z.weight(k),x)
  O.sign(k,x)

def rank(+k: Nat,+x: Nat,valid: Z.Below(x,Z.weight(1n+k)),+sign: {Z.high(k,x) == True{} : Bool}) ->
  Z.Below(S.rank(k,x),Z.weight(k)):
  %Equal.sym(Bool,Z.high(k,x),True{},sign) : Z.Below(S.offset(_,Z.weight(k),x),Z.weight(k))
  O.negative(k,x,valid,high(k,x,sign))

# With both ranks below h, v <= u+h < 2h <= v+2h.
def check(+k: Nat,+u: Nat,+v: Nat,a: Z.Below(u,Z.weight(k)),b: Z.Below(v,Z.weight(k))) ->
  {S.test(S.Minus{},k,u,v) == True{} : Bool}:
  +h = Z.weight(k)
  +m = Z.weight(1n+k)
  +w = Nat.add(u,h)
  T.both(Nat.is_le(v,w),Nat.is_lt(w,Nat.add(v,m)),
    T.floor(u,h,v,A.weaken(v,h,b)),
    %A.swap(m,v) : {Nat.is_lt(w,_) == True{} : Bool}
    R.smaller(w,Nat.add(m,v),A.room(w,m,v,
      %O.halves(k) : Z.Below(w,_)
      %A.swap(h,u) : Z.Below(_,Nat.add(h,h))
      A.offset_below(h,u,h,a))))

def twice(+k: Nat,+a: Nat,+b: Nat,va: Z.Below(a,Z.weight(1n+k)) & Z.Below(a,Z.weight(1n+k)),
          vb: Z.Below(b,Z.weight(1n+k)),
         na: {Z.high(k,a) == True{} : Bool},nb: {Z.high(k,b) == True{} : Bool}) ->
  {S.safe(S.Minus{},k,a,b) == True{} : Bool}:
  (vx,vy) = va
  %M.correct(S.Minus{},k,a,b,vx) : {_ == True{} : Bool}
  check(k,S.rank(k,a),S.rank(k,b),rank(k,a,vy,na),rank(k,b,vb,nb))

def safe(+k: Nat,+a: Nat,+b: Nat,va: Z.Below(a,Z.weight(1n+k)),vb: Z.Below(b,Z.weight(1n+k)),
         na: {Z.high(k,a) == True{} : Bool},nb: {Z.high(k,b) == True{} : Bool}) ->
  {S.safe(S.Minus{},k,a,b) == True{} : Bool}:
  twice(k,a,b,C.twice(a,Z.weight(1n+k),va),vb,na,nb)

# For b <= a there is no borrow. If b is negative the result is below
# the sign weight because a < 2h <= b+h.
def exact(n: Nat,a: Nat,b: Nat,le: Z.Below(b,1n+a)) ->
  {S.difference(n,a,b) == Nat.sub(a,b) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n: match le:
    case 0n 2n+j: match le:
    case 1n+i 0n: {==}
    case 1n+i 1n+j: exact(n,i,j,le)

def bounded(+k: Nat,+a: Nat,+b: Nat,va: Z.Below(a,Z.weight(1n+k)),nb: {Z.high(k,b) == True{} : Bool},
            order: Z.Below(b,1n+a) & Z.Below(b,1n+a)) ->
  Z.Below(S.difference(1n+k,a,b),Z.weight(k)):
  (lo,hi) = order
  +h = Z.weight(k)
  %Equal.sym(Nat,S.difference(1n+k,a,b),Nat.sub(a,b),exact(1n+k,a,b,lo)) : Z.Below(_,h)
  O.remove(b,a,h,
    %A.swap(h,b) : Z.Below(a,_)
    T.grow(a,Nat.add(h,h),Nat.add(h,b),
      %Equal.sym(Nat,Nat.add(h,h),Z.weight(1n+k),O.halves(k)) : Z.Below(a,_)
      va,T.shifted(h,h,b,high(k,b,nb))),hi)

def fit_nat(+k: Nat,+a: Nat,+b: Nat,va: Z.Below(a,Z.weight(1n+k)),nb: {Z.high(k,b) == True{} : Bool},
            le: A.Truth(Nat.is_le(b,a))) ->
  Z.Below(S.difference(1n+k,a,b),Z.weight(k)):
  bounded(k,a,b,va,nb,C.twice(b,1n+a,M.at_most(b,a,le)))

def fit(+k: Nat,+a: Nat,+b: Nat,va: Z.Below(a,Z.weight(1n+k)),
        na: {Z.high(k,a) == True{} : Bool},+nb: {Z.high(k,b) == True{} : Bool},
        le: A.Truth(Cmp.is_le(O.order(k,b,a)))) ->
  Z.Below(S.difference(1n+k,a,b),Z.weight(k)):
  fit_nat(k,a,b,va,nb,
    %na : A.Truth(Cmp.is_le(Z.order(True{},_,b,a)))
    %nb : A.Truth(Cmp.is_le(Z.order(_,Z.high(k,a),b,a)))
    le)

def sign(+s: Bool,t: Bool,b: Nat,lt: A.Truth(Cmp.is_lt(Z.order(s,t,b,0n)))) ->
  {s == True{} : Bool}:
  match s t b:
    case True{} _ _: {==}
    case False{} True{} _: match lt:
    case False{} False{} 0n: match lt:
    case False{} False{} 1n+j: match lt:

def negative(+k: Nat,+b: Nat,lt: A.Truth(Cmp.is_lt(O.order(k,b,0n)))) ->
  {Z.high(k,b) == True{} : Bool}:
  sign(Z.high(k,b),Z.high(k,0n),b,lt)
