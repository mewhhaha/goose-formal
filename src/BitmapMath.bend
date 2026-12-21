import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Edges.bend as E
import ./Leb.bend as V
import ./Positive.bend as P
import ./ProbeStep.bend as U
import ./ProbeTable.bend as T
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./Threshold.bend as H

# A right shift of a nonnegative cursor has no sign padding.
def down(+x: Nat,fit: Z.Below(x,Z.weight(63n))) ->
  {S.signed_shift(x,6n) == B.high(6n,x) : Nat}:
  %Equal.sym(Bool,Z.high(63n,x),False{},T.sign(63n,x,fit)) :
    {B.fill(_,58n,6n,B.high(6n,x)) == B.high(6n,x) : Nat}
  {==}

# The last row may be incremented to the one-past-the-end cursor.
def widen_step(+k: Nat,+w: Nat,+x: Nat,fit: Z.Below(x,Z.weight(k)),small: Z.Below(k,w)) ->
  Z.Below(1n+x,Z.weight(w)):
  H.grow(1n+x,1n+Z.weight(k),Z.weight(w),fit,T.small(k,w,small))

def room(+x: Nat,fit: Z.Below(x,Z.weight(32n))) -> Z.Below(1n+x,Z.weight(63n)):
  widen_step(32n,63n,x,fit,Unit{})

def increment(+x: Nat,fit: Z.Below(x,Z.weight(32n))) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(1n+x) : S.Value}:
  U.plus_one(63n,x,room(x,fit))

# Combining a word number with its bit index concatenates two disjoint
# ranges of bits. The widths need not be equal.
def packed(+lo: List<&2,Bool>,+hi: List<&2,Bool>) ->
  Z.Below(B.join(B.width(lo),B.value(lo),B.value(hi)),Z.weight(Nat.add(B.width(lo),B.width(hi)))):
  +bits = B.union(lo,B.zeros(B.width(lo),hi))
  %B.disjoint_or(lo,hi) : Z.Below(_,Z.weight(Nat.add(B.width(lo),B.width(hi))))
  %B.total_width(lo,hi) : Z.Below(B.value(bits),Z.weight(_))
  B.bounded(bits)

def join(+a: Nat,+b: Nat,+x: Nat,+y: Nat,p: Z.Below(x,Z.weight(a)),q: Z.Below(y,Z.weight(b))) ->
  Z.Below(B.join(a,x,y),Z.weight(Nat.add(a,b))):
  +lo = B.digits(a,x)
  +hi = B.digits(b,y)
  %B.recover(a,x,p) : Z.Below(B.join(a,_,y),Z.weight(Nat.add(a,b)))
  %B.recover(b,y,q) : Z.Below(B.join(a,B.value(lo),_),Z.weight(Nat.add(a,b)))
  %B.size(a,x) : Z.Below(B.join(_,B.value(lo),B.value(hi)),Z.weight(Nat.add(_,b)))
  %B.size(b,y) : Z.Below(B.join(B.width(lo),B.value(lo),B.value(hi)),Z.weight(Nat.add(B.width(lo),_)))
  packed(lo,hi)

def together(+a: Nat,+b: Nat,+x: Nat,+y: Nat,p: Z.Below(x,Z.weight(a)),q: Z.Below(y,Z.weight(b))) ->
  Z.Below(Nat.add(B.shift(a,y),x),Z.weight(Nat.add(a,b))):
  %A.swap(x,B.shift(a,y)) : Z.Below(_,Z.weight(Nat.add(a,b)))
  join(a,b,x,y,p,q)

# Transport the width while it is still symbolic. Asking the checker
# to normalize weights such as 2^38 directly would expand a unary Nat.
def resize(+a: Nat,+b: Nat,+x: Nat,eq: {a == b : Nat},fit: Z.Below(x,Z.weight(a))) ->
  Z.Below(x,Z.weight(b)):
  %eq : Z.Below(x,Z.weight(_))
  fit

def bound(+g: Nat,+k: Nat,p: Z.Below(g,Z.weight(32n)),q: Z.Below(k,64n)) ->
  Z.Below(Nat.add(B.shift(6n,g),k),Z.weight(38n)):
  resize(Nat.add(6n,32n),38n,Nat.add(B.shift(6n,g),k),{==},together(6n,32n,k,g,q,p))

def add(+x: Nat,+y: Nat,fit: Z.Below(Nat.add(x,y),Z.weight(63n)) & Z.Below(Nat.add(x,y),Z.weight(63n))) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(B.low(64n,x)),S.word(y)) == S.word(Nat.add(x,y)) : S.Value}:
  (p,q) = fit
  %Equal.sym(Nat,B.low(64n,x),x,B.recover(64n,x,P.extend(63n,x,A.first_addend(x,y,Z.weight(63n),p)))) :
    {S.calculate(S.Plus{},False{},S.Exact{},S.word(_),S.word(y)) == S.word(Nat.add(x,y)) : S.Value}
  P.exact(63n,x,y,C.twice(Nat.add(x,y),Z.weight(63n),q))

def combine(+g: Nat,+k: Nat,p: Z.Below(g,Z.weight(32n)),q: Z.Below(k,64n)) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(B.low(64n,B.shift(6n,g))),S.word(k)) ==
   S.word(Nat.add(B.shift(6n,g),k)) : S.Value}:
  +sum = Nat.add(B.shift(6n,g),k)
  fits = resize(Nat.add(25n,38n),63n,sum,{==},P.widen(25n,38n,sum,bound(g,k,p,q)))
  add(B.shift(6n,g),k,C.twice(sum,Z.weight(63n),fits))

def quotient(+x: Nat,fit: Z.Below(x,Z.weight(63n))) ->
  Z.Below(B.high(6n,x),Z.weight(63n)):
  resize(Nat.add(6n,57n),63n,B.high(6n,x),{==},P.widen(6n,57n,B.high(6n,x),
    V.quotient(6n,57n,x,resize(63n,Nat.add(6n,57n),x,{==},fit))))

# The first scan may start at -1. Its signed rank is one less than
# zero's rank. Adding one reaches zero without signed overflow even
# though the unsigned representation wraps.
def prior(+k: Nat) -> {S.rank(k,Z.mask(1n+k)) == Z.mask(k) : Nat}:
  +m = Z.mask(1n+k)
  +h = Z.weight(k)
  R.unique(m,S.rank(k,m),Z.mask(k),O.fits(k,m,R.self(m)),E.max_fit(k),
    R.join(m,S.rank(k,m),Nat.add(h,m),Z.mask(k),O.residue(k,m),
      %A.swap(m,h) : R.Cong(m,_,Z.mask(k))
      R.undo(m,Z.mask(k))))

def one_rank(+k: Nat,fit: Z.Below(1n,Z.weight(k))) ->
  {Nat.add(Z.weight(k),Z.weight(k)) == Nat.add(S.rank(k,Z.mask(1n+k)),S.rank(k,1n)) : Nat}:
  +h = Z.weight(k)
  +m = Z.mask(k)
  %Equal.sym(Nat,S.rank(k,Z.mask(1n+k)),m,prior(k)) : {Nat.add(h,h) == Nat.add(_,S.rank(k,1n)) : Nat}
  %Equal.sym(Nat,S.rank(k,1n),Nat.add(h,1n),P.rank(k,1n,fit)) : {Nat.add(h,h) == Nat.add(m,_) : Nat}
  %A.swap(1n,h) : {Nat.add(h,h) == Nat.add(m,_) : Nat}
  %Equal.sym(Nat,Nat.add(m,1n+h),1n+Nat.add(m,h),A.right_succ(m,h)) : {Nat.add(h,h) == _ : Nat}
  {==}

def first(+k: Nat,fit: Z.Below(1n,Z.weight(k))) ->
  {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(Z.mask(1n+k)),S.word(1n)) == S.word(0n) : S.Value}:
  +m = Z.mask(1n+k)
  +u = S.rank(k,m)
  +v = S.rank(k,1n)
  +sum = S.sum(1n+k,m,1n)
  %M.correct(S.Plus{},k,m,1n,R.self(m)) : {S.checked(_,sum) == S.word(0n) : S.Value}
  %Equal.sym(Bool,S.test(S.Plus{},k,u,v),True{},
    M.complete(S.Plus{},k,u,v,Z.weight(k),E.min_fit(k),one_rank(k,fit))) :
    {S.checked(_,sum) == S.word(0n) : S.Value}
  %Equal.sym(Nat,sum,Nat.mod(Nat.add(m,1n),1n+m),D.addition(1n+k,m,1n)) :
    {S.word(_) == S.word(0n) : S.Value}
  %Equal.sym(Nat,Nat.mod(Nat.add(m,1n),1n+m),0n,R.undo(m,0n)) : {S.word(_) == S.word(0n) : S.Value}
  {==}

def valid(+x: Nat) -> Bool:
  Bool.or(S.negative_equal(0n,x),Bool.not(Z.high(63n,1n+x)))

def cell(+x: Nat) -> Nat:
  Bool.pick(Nat,S.negative_equal(0n,x),0n,1n+x)

def from_sentinel(+k: Nat,+w: Nat,+x: Nat,fit: Z.Below(1n,Z.weight(k)),
                  width: {w == 1n+k : Nat},eq: {x == Z.mask(w) : Nat}) ->
  {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(0n) : S.Value}:
  %Equal.sym(Nat,x,Z.mask(1n+k),%width : {x == Z.mask(_) : Nat} eq) :
    {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(_),S.word(1n)) == S.word(0n) : S.Value}
  first(k,fit)

def positive(+k: Nat,+x: Nat,fit: Z.Below(1n+x,Z.weight(k)) & Z.Below(1n+x,Z.weight(k))) ->
  {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(1n+x) : S.Value} &
    Z.Below(1n+x,Z.weight(k)):
  (p,q) = fit
  (U.plus_one(k,x,p),q)

def entry(+k: Nat,+w: Nat,+x: Nat,+neg: Bool,fit: Z.Below(1n,Z.weight(k)),
          width: {w == 1n+k : Nat},same: {neg == Nat.is_eq(x,Z.mask(w)) : Bool},
          ok: A.Truth(Bool.or(neg,Bool.not(Z.high(k,1n+x))))) ->
  {S.calculate_at(k,S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) ==
    S.word(Bool.pick(Nat,neg,0n,1n+x)) : S.Value} & Z.Below(Bool.pick(Nat,neg,0n,1n+x),Z.weight(k)):
  match neg:
    case True{}:
      eq = Q.identical(x,Z.mask(w),%same : A.Truth(_) ok)
      (from_sentinel(k,w,x,fit,width,eq),Unit{})
    case False{}:
      positive(k,x,C.twice(1n+x,Z.weight(k),R.below(1n+x,Z.weight(k),
        %Z.within(k,1n+x) : A.Truth(_)
        ok)))

# Specialize the generic entry proof at the actual width. Keep the
# expression for cell(x) in each component to avoid unfolding 2^63.
def start(+x: Nat,ok: A.Truth(valid(x))) ->
  {S.calculate_at(63n,S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) ==
    S.word(Bool.pick(Nat,S.negative_equal(0n,x),0n,1n+x)) : S.Value} &
    Z.Below(Bool.pick(Nat,S.negative_equal(0n,x),0n,1n+x),Z.weight(63n)):
  entry(63n,64n,x,S.negative_equal(0n,x),Unit{},{==},G.minus_one(x),ok)
