import Base
import ./RootNumber.bend as N
import ./Complement.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Arithmetic.bend as M
import ./Threshold.bend as T
import ./Positive.bend as P
import ./Residue.bend as R
import ./Division.bend as D
import ./SignedGroups.bend as G
import ./Divide.bend as Q

# A residue is smaller than the absolute divisor, which is at most
# half a period. Negating a positive residue sets its sign bit.
def small(+k: Nat,+x: Nat,fit: Z.Below(x,Z.weight(k))) ->
  {Z.high(k,x) == False{} : Bool}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,h),Z.sign_threshold(k,x)) :
    {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(x,h),LT{},O.less(x,h,fit)) :
    {Cmp.is_ge(_) == False{} : Bool}
  {==}

def large(+k: Nat,+x: Nat,fit: Z.Below(Z.weight(k),1n+x)) ->
  {Z.high(k,x) == True{} : Bool}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,h),Z.sign_threshold(k,x)) :
    {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_ge(x,h),Nat.is_le(h,x),T.reverse(x,h)) :
    {_ == True{} : Bool}
  T.le(h,x,fit)

def negated(+k: Nat,+x: Nat,pair: Z.Below(x,Z.weight(k)) & Z.Below(x,Z.weight(k))) ->
  {Z.high(k,Nat.sub(Z.weight(1n+k),x)) == True{} : Bool}:
  (fit,next) = pair
  +h = Z.weight(k)
  +w = Z.weight(1n+k)
  +v = Nat.sub(w,x)
  large(k,v,O.strip(x,h,1n+v,
    %Equal.sym(Nat,Nat.add(x,1n+v),1n+Nat.add(x,v),A.right_succ(x,v)) : Z.Below(Nat.add(x,h),_)
    %Equal.sym(Nat,Nat.add(x,v),w,O.restore(w,x,A.weaken(x,w,P.extend(k,x,fit)))) : Z.Below(Nat.add(x,h),1n+_)
    %O.halves(k) : Z.Below(Nat.add(x,h),1n+_)
    %A.swap(h,x) : Z.Below(_,1n+Nat.add(h,h))
    T.shifted(h,x,h,A.weaken(x,h,next))))

# If v encodes -r, then v+d is exactly one period plus d-r.
def added(+width: Nat,+r: Nat,+d: Nat,+out: Nat,
          fits: Z.Below(r,Z.weight(width)),bound: Z.Below(out,Z.weight(width)),
          eq: {Nat.add(out,r) == d : Nat}) ->
  {S.sum(width,Nat.sub(Z.weight(width),r),d) == out : Nat}:
  +w = Z.weight(width)
  +v = Nat.sub(w,r)
  +m = Z.mask(width)
  %Equal.sym(Nat,S.sum(width,v,d),Nat.mod(Nat.add(v,d),w),M.addition(width,v,d)) :
    {_ == out : Nat}
  %eq : {Nat.mod(Nat.add(v,_),w) == out : Nat}
  %A.swap(r,out) : {Nat.mod(Nat.add(v,_),w) == out : Nat}
  %B.associate(v,r,out) : {Nat.mod(_,w) == out : Nat}
  %Equal.sym(Nat,Nat.add(v,r),w,M.restore(w,r,A.weaken(r,w,fits))) :
    {Nat.mod(Nat.add(_,out),w) == out : Nat}
  %R.exact(m,out,bound) : {Nat.mod(Nat.add(w,out),w) == _ : Nat}
  R.add_period(m,out)

def correct(+k: Nat,+raw: Nat,d: Nat) -> Nat:
  Bool.pick(Nat,Z.high(k,raw),S.sum(1n+k,raw,d),raw)

def negative(+k: Nat,+m: Nat,+i: Nat,fit: Z.Below(m,Z.weight(k)),
             both: Z.Below(1n+i,Z.weight(k)) & Z.Below(1n+i,Z.weight(k)),
             split: Z.Below(Nat.sub(m,i),1n+m) & {Nat.add(Nat.sub(m,i),1n+i) == 1n+m : Nat}) ->
  {correct(k,Nat.sub(Z.weight(1n+k),1n+i),1n+m) == Nat.sub(m,i) : Nat}:
  (ok,other) = both
  (limit,eq) = split
  +v = Nat.sub(Z.weight(1n+k),1n+i)
  +d = Nat.sub(m,i)
  %Equal.sym(Bool,Z.high(k,v),True{},negated(k,1n+i,C.twice(1n+i,Z.weight(k),ok))) :
    {Bool.pick(Nat,_,S.sum(1n+k,v,1n+m),v) == d : Nat}
  added(1n+k,1n+i,1n+m,d,P.extend(k,1n+i,other),P.extend(k,d,T.grow(d,1n+m,Z.weight(k),limit,fit)),eq)

def inputs(+k: Nat,+m: Nat,+i: Nat,
           divisors: Z.Below(m,Z.weight(k)) & Z.Below(m,Z.weight(k)),
           residues: Z.Below(1n+i,1n+m) & Z.Below(1n+i,1n+m)) ->
  {correct(k,Nat.sub(Z.weight(1n+k),1n+i),1n+m) == Nat.sub(m,i) : Nat}:
  (a,b) = divisors
  (p,q) = residues
  negative(k,m,i,a,C.twice(1n+i,Z.weight(k),T.grow(1n+i,1n+m,Z.weight(k),p,b)),D.corrected(True{},m,1n+i,q))

def adjusted(+k: Nat,+neg: Bool,+m: Nat,+r: Nat,fit: Z.Below(m,Z.weight(k)),
             valid: Z.Below(r,1n+m)) ->
  {correct(k,S.signed_bits(1n+k,neg,r),1n+m) == D.euclid(neg,m,r) : Nat}:
  match neg r:
    case False{} +v:
      %Equal.sym(Bool,Z.high(k,v),False{},small(k,v,T.grow(v,1n+m,Z.weight(k),valid,fit))) :
        {Bool.pick(Nat,_,S.sum(1n+k,v,1n+m),v) == v : Nat}
      {==}
    case True{} 0n:
      %Equal.sym(Bool,Z.high(k,0n),False{},G.none(k)) :
        {Bool.pick(Nat,_,S.sum(1n+k,0n,1n+m),0n) == 0n : Nat}
      {==}
    case True{} 1n++i:
      inputs(k,m,i,C.twice(m,Z.weight(k),fit),C.twice(1n+i,1n+m,valid))

# For y != 0 the magnitude of the signed divisor is 1+m. Even MIN
# meets the bound because m is strictly smaller than the sign bit.
def tail(k: Nat,s: Bool,y: Nat) -> Nat:
  match s:
    case True{}: Nat.sub(Z.mask(1n+k),1n+y)
    case False{}: y

def divisor(+k: Nat,+s: Bool,+y: Nat,
            valid: Z.Below(1n+y,Z.weight(1n+k)) & Z.Below(1n+y,Z.weight(1n+k)),
            half: O.Half(s,Z.weight(k),1n+y)) ->
  {S.absolute_at(k,s,1n+y) == 1n+tail(k,s,y) : Nat} & Z.Below(tail(k,s,y),Z.weight(k)):
  match s:
    case True{}:
      (p,q) = valid
      (N.next(Z.mask(1n+k),1n+y,p),N.small(k,1n+y,q,half))
    case False{}: ({==},B.lower(y,Z.weight(k),half))

def choice(+k: Nat,+s: Bool,+y: Nat) ->
  {Bool.pick(Nat,s,S.difference(1n+k,0n,1n+y),1n+y) == S.absolute_at(k,s,1n+y) : Nat}:
  match s:
    case True{}: {==}
    case False{}: {==}

def absolute(+k: Nat,+y: Nat) ->
  {Bool.pick(Nat,Cmp.is_lt(Z.order(Z.high(k,y),False{},y,0n)),S.difference(1n+k,0n,y),y) ==
   S.absolute_at(k,Z.high(k,y),y) : Nat}:
  match y:
    case 0n:
      %Equal.sym(Bool,Z.high(k,0n),False{},G.none(k)) :
        {Bool.pick(Nat,Cmp.is_lt(Z.order(_,False{},0n,0n)),S.difference(1n+k,0n,0n),0n) == S.absolute_at(k,_,0n) : Nat}
      {==}
    case 1n++i:
      +s = Z.high(k,1n+i)
      %Equal.sym(Bool,Cmp.is_lt(Z.order(s,False{},1n+i,0n)),s,G.sign_test(s,1n+i)) :
        {Bool.pick(Nat,_,S.difference(1n+k,0n,1n+i),1n+i) == S.absolute_at(k,s,1n+i) : Nat}
      choice(k,s,i)

def correction(+raw: Nat,+y: Nat) ->
  {S.adjust(raw,y) == correct(63n,raw,S.absolute_at(63n,Q.sign(y),y)) : Nat}:
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(raw,0n)),Q.sign(raw),G.sign_test(Q.sign(raw),raw)) :
    {Bool.pick(Nat,_,S.sum(64n,raw,S.abs_divisor(y)),raw) == correct(63n,raw,S.absolute_at(63n,Q.sign(y),y)) : Nat}
  %absolute(63n,y) : {correct(63n,raw,S.abs_divisor(y)) == correct(63n,raw,_) : Nat}
  {==}

def magnitude(+k: Nat,+x: Nat) -> Nat:
  S.absolute_at(k,Z.high(k,x),x)

def value(answer: D.Answer) -> S.Value:
  match answer:
    case D.Nonnegative{n}: S.word(n)
    case _: S.Fault{}

def expected(+k: Nat,+x: Nat,s: Bool,d: Nat) -> S.Value:
  value(D.source(True{},False{},0n,Z.high(k,x),s,magnitude(k,x),d))

def raw(+k: Nat,x: Nat,d: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n++i: S.signed_bits(1n+k,Z.high(k,1n+i),Nat.mod(magnitude(k,1n+i),d))

def one(+k: Nat,+x: Nat,+s: Bool,+m: Nat,fit: Z.Below(m,Z.weight(k))) ->
  {S.word(correct(k,raw(k,x,1n+m),1n+m)) == expected(k,x,s,1n+m) : S.Value}:
  match x:
    case 0n:
      %Equal.sym(Bool,Z.high(k,0n),False{},G.none(k)) :
        {S.word(Bool.pick(Nat,_,S.sum(1n+k,0n,1n+m),0n)) ==
         value(D.source(True{},False{},0n,_,s,S.absolute_at(k,_,0n),1n+m)) : S.Value}
      {==}
    case 1n++i:
      +neg = Z.high(k,1n+i)
      +a = magnitude(k,1n+i)
      +r = Nat.mod(a,1n+m)
      %adjusted(k,neg,m,r,fit,R.fits(m,a)) :
        {S.word(correct(k,raw(k,1n+i,1n+m),1n+m)) == S.word(_) : S.Value}
      {==}

def certified(+k: Nat,+x: Nat,+s: Bool,+d: Nat,+m: Nat,
              bounds: {d == 1n+m : Nat} & Z.Below(m,Z.weight(k))) ->
  {S.word(correct(k,raw(k,x,d),d)) == expected(k,x,s,d) : S.Value}:
  (eq,fit) = bounds
  %Equal.sym(Nat,d,1n+m,eq) :
    {S.word(correct(k,raw(k,x,_),_)) == expected(k,x,s,_) : S.Value}
  one(k,x,s,m,fit)

def observed(+k: Nat,+x: Nat,+y: Nat) -> S.Value:
  S.checked(Bool.not(Nat.is_eq(y,0n)),correct(k,S.rem_at(k,x,y),magnitude(k,y)))

def verified(+k: Nat,+x: Nat,+y: Nat,fit: Z.Below(y,Z.weight(1n+k))) ->
  {observed(k,x,y) == expected(k,x,Z.high(k,y),magnitude(k,y)) : S.Value}:
  match x y:
    case _ 0n:
      %Equal.sym(Bool,Z.high(k,0n),False{},G.none(k)) :
        {S.Fault{} == expected(k,x,_,S.absolute_at(k,_,0n)) : S.Value}
      {==}
    case 0n 1n++j:
      +s = Z.high(k,1n+j)
      certified(k,0n,s,magnitude(k,1n+j),tail(k,s,j),
        divisor(k,s,j,C.twice(1n+j,Z.weight(1n+k),fit),O.sign(k,1n+j)))
    case 1n++i 1n++j:
      +s = Z.high(k,1n+j)
      certified(k,1n+i,s,magnitude(k,1n+j),tail(k,s,j),
        divisor(k,s,j,C.twice(1n+j,Z.weight(1n+k),fit),O.sign(k,1n+j)))

law euclidean:
  for +x: Nat
  for +y: Nat
  for fit: Z.Below(y,Z.weight(64n))
  {S.remainder(x,y) == value(D.source(True{},False{},0n,Q.sign(x),Q.sign(y),Q.magnitude(x),Q.magnitude(y))) : S.Value}

def euclidean(x,y,fit):
  +x = x
  +y = y
  %Equal.sym(Nat,S.adjust(S.rem_signed(x,y),y),correct(63n,S.rem_signed(x,y),Q.magnitude(y)),
    correction(S.rem_signed(x,y),y)) :
    {S.checked(Bool.not(Nat.is_eq(y,0n)),_) == expected(63n,x,Q.sign(y),Q.magnitude(y)) : S.Value}
  verified(63n,x,y,fit)
