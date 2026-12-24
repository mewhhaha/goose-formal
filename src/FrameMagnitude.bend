import Base
import ./Arithmetic.bend as U
import ./Bounds.bend as A
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./RegionInterval.bend as I
import ./RegionMagnitude.bend as M
import ./RegionJoin.bend as J
import ./RegionRule.bend as Q
import ./RegionCache.bend as C
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as V
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# A record exchanges the size of a field for its frame. The difference of
# two signed words is at most the sum of their magnitudes, like a sum.
def close(+h: Nat,+u: Nat,+v: Nat,+m: Nat,+n: Nat,lo: G.Le(h,Nat.add(u,m)),hi: G.Le(v,Nat.add(h,n))) ->
  G.Le(v,Nat.add(u,Nat.add(m,n))):
  %G.assoc(u,m,n) : G.Le(v,_)
  G.chain(v,Nat.add(h,n),Nat.add(Nat.add(u,m),n),hi,G.right(n,h,Nat.add(u,m),lo))

def apart(+h: Nat,+u: Nat,+v: Nat,+m: Nat,+n: Nat,lo: G.Le(h,Nat.add(v,n)),hi: G.Le(u,Nat.add(h,m))) ->
  G.Le(u,Nat.add(v,Nat.add(m,n))):
  %A.swap(n,m) : G.Le(u,Nat.add(v,_))
  close(h,v,u,n,m,lo,hi)

def swirl(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),G.assoc(a,b,c)) : {_ == Nat.add(Nat.add(a,c),b) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,c),b),Nat.add(a,Nat.add(c,b)),G.assoc(a,c,b)) : {Nat.add(a,Nat.add(b,c)) == _ : Nat}
  %A.swap(b,c) : {Nat.add(a,Nat.add(b,c)) == Nat.add(a,_) : Nat}
  {==}

def above(+k: Nat,+v: Nat,+w: Nat,small: Z.Below(w,Z.weight(k))) ->
  Z.Below(Nat.add(Nat.add(v,w),Z.weight(k)),Nat.add(v,Z.weight(1n+k))):
  +h = Z.weight(k)
  %Equal.sym(Nat,Nat.add(Nat.add(v,w),h),Nat.add(v,Nat.add(w,h)),G.assoc(v,w,h)) : Z.Below(_,Nat.add(v,Z.weight(1n+k)))
  %O.halves(k) : Z.Below(Nat.add(v,Nat.add(w,h)),Nat.add(v,_))
  %A.swap(h,w) : Z.Below(Nat.add(v,_),Nat.add(v,Nat.add(h,h)))
  A.offset_below(v,Nat.add(h,w),Nat.add(h,h),A.offset_below(h,w,h,small))

def fits(+k: Nat,+u: Nat,+v: Nat,+w: Nat,+small: {Z.high(k,w) == False{} : Bool},
         one: G.Le(v,Nat.add(u,w)),two: G.Le(u,Nat.add(v,w))) ->
  {S.representable(k,Nat.add(u,Z.weight(k)),v) == True{} : Bool}:
  +h = Z.weight(k)
  T.both(Nat.is_le(v,Nat.add(u,h)),Nat.is_lt(Nat.add(u,h),Nat.add(v,Z.weight(1n+k))),
    T.le(v,Nat.add(u,h),G.chain(v,Nat.add(u,w),Nat.add(u,h),one,G.left(u,w,h,A.weaken(w,h,M.below(k,w,small))))),
    R.smaller(Nat.add(u,h),Nat.add(v,Z.weight(1n+k)),
      F.strict(Nat.add(u,h),Nat.add(Nat.add(v,w),h),Nat.add(v,Z.weight(1n+k)),G.right(h,u,Nat.add(v,w),two),above(k,v,w,M.below(k,w,small)))))

def result(+k: Nat,+x: Nat,+u: Nat,+v: Nat,+w: Nat,word: Z.Below(x,Z.weight(1n+k)),
           +eq: {Nat.add(v,S.rank(k,x)) == Nat.add(u,Z.weight(k)) : Nat},one: G.Le(v,Nat.add(u,w)),two: G.Le(u,Nat.add(v,w))) ->
  G.Le(S.absolute_at(k,Z.high(k,x),x),w):
  +h = Z.weight(k)
  +r = S.rank(k,x)
  I.absolute(k,x,Z.high(k,x),w,word,O.sign(k,x),
    I.strip(v,h,Nat.add(r,w),
      %G.assoc(v,r,w) : G.Le(Nat.add(v,h),_)
      %Equal.sym(Nat,Nat.add(v,r),Nat.add(u,h),eq) : G.Le(Nat.add(v,h),Nat.add(_,w))
      %swirl(u,w,h) : G.Le(Nat.add(v,h),_)
      G.right(h,v,Nat.add(u,w),one)),
    I.strip(v,r,Nat.add(h,w),
      %Equal.sym(Nat,Nat.add(v,r),Nat.add(u,h),eq) : G.Le(_,Nat.add(v,Nat.add(h,w)))
      %A.swap(w,h) : G.Le(Nat.add(u,h),Nat.add(v,_))
      %G.assoc(v,w,h) : G.Le(Nat.add(u,h),_)
      G.right(h,u,Nat.add(v,w),two)))

def one(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: M.Bound(k,a,m),+right: M.Bound(k,b,n)) ->
  G.Le(S.rank(k,b),Nat.add(S.rank(k,a),Nat.add(m,n))):
  close(Z.weight(k),S.rank(k,a),S.rank(k,b),m,n,
    I.lower(k,a,Z.high(k,a),m,M.word_at(k,a,m,left),O.sign(k,a),M.abs_at(k,a,m,left)),
    I.upper(k,b,Z.high(k,b),n,M.word_at(k,b,n,right),O.sign(k,b),M.abs_at(k,b,n,right)))

def two(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: M.Bound(k,a,m),+right: M.Bound(k,b,n)) ->
  G.Le(S.rank(k,a),Nat.add(S.rank(k,b),Nat.add(m,n))):
  apart(Z.weight(k),S.rank(k,a),S.rank(k,b),m,n,
    I.lower(k,b,Z.high(k,b),n,M.word_at(k,b,n,right),O.sign(k,b),M.abs_at(k,b,n,right)),
    I.upper(k,a,Z.high(k,a),m,M.word_at(k,a,m,left),O.sign(k,a),M.abs_at(k,a,m,left)))

def less_safe(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: M.Bound(k,a,m),+right: M.Bound(k,b,n),
              small: {Z.high(k,Nat.add(m,n)) == False{} : Bool}) -> {S.safe(S.Minus{},k,a,b) == True{} : Bool}:
  %V.correct(S.Minus{},k,a,b,M.word_at(k,a,m,left)) : {_ == True{} : Bool}
  fits(k,S.rank(k,a),S.rank(k,b),Nat.add(m,n),small,one(k,a,b,m,n,left,right),two(k,a,b,m,n,left,right))

def less(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: M.Bound(k,a,m),+right: M.Bound(k,b,n),
         small: {Z.high(k,Nat.add(m,n)) == False{} : Bool}) -> M.Bound(k,S.difference(1n+k,a,b),Nat.add(m,n)):
  +t = S.difference(1n+k,a,b)
  +ok = S.safe(S.Minus{},k,a,b)
  M.bound(k,t,Nat.add(m,n),U.fits(S.Minus{},1n+k,a,b,M.word_at(k,a,m,left)),
    result(k,t,S.rank(k,a),S.rank(k,b),Nat.add(m,n),U.fits(S.Minus{},1n+k,a,b,M.word_at(k,a,m,left)),
      V.sound(S.Minus{},k,a,b,M.word_at(k,a,m,left),M.word_at(k,b,n,right),
        %Equal.sym(Bool,ok,True{},less_safe(k,a,b,m,n,left,right,small)) : A.Truth(_) Unit{}),
      one(k,a,b,m,n,left,right),two(k,a,b,m,n,left,right)))

# Frames are full signed words, so their sums get 63 bits of magnitude.
def Fits(+x: Nat,n: Nat) -> Data:
  M.Bound(63n,x,n)

def Small(n: Nat) -> Data:
  {Z.high(63n,n) == False{} : Bool}

def down(+a: Nat,+b: Nat,le: G.Le(a,b),ok: Small(b)) -> Small(a):
  M.limit(63n,a,b,le,ok)

def plus(+a: Nat,+b: Nat,+m: Nat,+n: Nat,+ys: List<&2,List<&2,Nat>>,left: Fits(a,m),right: Fits(b,n),small: Small(Nat.add(m,n))) ->
  {Q.add(S.calculate(S.Plus{},False{},S.Exact{},S.word(a),S.word(b)),ys) == C.Width{S.sum(64n,a,b),ys} : C.Reply}:
  +w = S.sum(64n,a,b)
  %Equal.sym(Bool,S.safe(S.Plus{},63n,a,b),True{},M.safe_at(63n,a,b,m,n,left,right,small)) :
    {Q.add(S.checked(_,w),ys) == C.Width{w,ys} : C.Reply}
  {==}

def minus(+a: Nat,+b: Nat,+m: Nat,+n: Nat,+ys: List<&2,List<&2,Nat>>,left: Fits(a,m),right: Fits(b,n),small: Small(Nat.add(m,n))) ->
  {Q.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)),ys) == C.Width{S.difference(64n,a,b),ys} : C.Reply}:
  +w = S.difference(64n,a,b)
  %Equal.sym(Bool,S.safe(S.Minus{},63n,a,b),True{},less_safe(63n,a,b,m,n,left,right,small)) :
    {Q.add(S.checked(_,w),ys) == C.Width{w,ys} : C.Reply}
  {==}
