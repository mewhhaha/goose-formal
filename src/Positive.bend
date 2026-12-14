import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Arithmetic.bend as D
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Complement.bend as C
import ./Threshold.bend as T

# A nonnegative sum below the sign weight fits both the signed
# interval and the full word. This is the common case for byte counts.
def extend(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) ->
  Z.Below(x,Z.weight(1n+k)):
  %O.halves(k) : Z.Below(x,_)
  A.room(x,Z.weight(k),Z.weight(k),fit)

def widen(extra: Nat, +k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) ->
  Z.Below(x,Z.weight(Nat.add(extra,k))):
  match extra:
    case 0n:
      fit
    case 1n+n:
      +n = n
      extend(Nat.add(n,k),x,widen(n,k,x,fit))

def rank(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) ->
  {S.rank(k,x) == Nat.add(Z.weight(k),x) : Nat}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,h),Z.sign_threshold(k,x)) :
    {S.offset(_,h,x) == Nat.add(h,x) : Nat}
  %Equal.sym(Cmp,Nat.cmp(x,h),LT{},O.less(x,h,fit)) :
    {S.offset(Cmp.is_ge(_),h,x) == Nat.add(h,x) : Nat}
  {==}

def equation(+k: Nat, +x: Nat, +y: Nat,
             a: Z.Below(x,Z.weight(k)), b: Z.Below(y,Z.weight(k))) ->
  {Nat.add(Z.weight(k),Nat.add(Z.weight(k),Nat.add(x,y))) ==
   Nat.add(S.rank(k,x),S.rank(k,y)) : Nat}:
  +h = Z.weight(k)
  %Equal.sym(Nat,S.rank(k,x),Nat.add(h,x),rank(k,x,a)) : {Nat.add(h,Nat.add(h,Nat.add(x,y))) == Nat.add(_,S.rank(k,y)) : Nat}
  %Equal.sym(Nat,S.rank(k,y),Nat.add(h,y),rank(k,y,b)) : {Nat.add(h,Nat.add(h,Nat.add(x,y))) == Nat.add(Nat.add(h,x),_) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(h,x),Nat.add(h,y)),Nat.add(h,Nat.add(h,Nat.add(x,y))),M.gather(h,x,y))

def complete(+k: Nat, +x: Nat, +y: Nat, small: Z.Below(x,Z.weight(k)) & Z.Below(x,Z.weight(k)),
             b: Z.Below(y,Z.weight(k)), z: Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.safe(S.Plus{},k,x,y) == True{} : Bool}:
  (a,p) = small
  +h = Z.weight(k)
  +s = Nat.add(x,y)
  %M.correct(S.Plus{},k,x,y,extend(k,x,p)) : {_ == True{} : Bool}
  M.complete(S.Plus{},k,S.rank(k,x),S.rank(k,y),Nat.add(h,s),
    %O.halves(k) : Z.Below(Nat.add(h,s),_)
    A.offset_below(h,s,h,z),equation(k,x,y,a,b))

def both(+k: Nat, +x: Nat, +y: Nat, a: Z.Below(Nat.add(x,y),Z.weight(k)),
         bc: Z.Below(Nat.add(x,y),Z.weight(k)) & Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.safe(S.Plus{},k,x,y) == True{} : Bool}:
  (b,c) = bc
  +h = Z.weight(k)
  complete(k,x,y,C.twice(x,h,A.first_addend(x,y,h,a)),A.second_addend(x,y,h,b),c)

def repeat_sum(+k: Nat, +x: Nat, +y: Nat,
               fit: Z.Below(Nat.add(x,y),Z.weight(k)) & Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.safe(S.Plus{},k,x,y) == True{} : Bool}:
  (p,q) = fit
  both(k,x,y,p,C.twice(Nat.add(x,y),Z.weight(k),q))

def safe(+k: Nat, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.safe(S.Plus{},k,x,y) == True{} : Bool}:
  repeat_sum(k,x,y,C.twice(Nat.add(x,y),Z.weight(k),fit))

def residue(+k: Nat, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.sum(k,x,y) == Nat.add(x,y) : Nat}:
  +s = Nat.add(x,y)
  %Equal.sym(Nat,S.sum(k,x,y),Nat.mod(s,Z.weight(k)),D.addition(k,x,y)) : {_ == s : Nat}
  R.exact(Z.mask(k),s,fit)

def exact(+k: Nat, +x: Nat, +y: Nat,
          fits: Z.Below(Nat.add(x,y),Z.weight(k)) & Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.checked(S.safe(S.Plus{},k,x,y),S.sum(1n+k,x,y)) == S.word(Nat.add(x,y)) : S.Value}:
  (p,q) = fits
  +s = Nat.add(x,y)
  %Equal.sym(Bool,S.safe(S.Plus{},k,x,y),True{},safe(k,x,y,p)) :
    {S.checked(_,S.sum(1n+k,x,y)) == S.word(s) : S.Value}
  %residue(1n+k,x,y,extend(k,s,q)) : {S.word(S.sum(1n+k,x,y)) == S.word(_) : S.Value}
  {==}

def factor(+x: Nat, +y: Nat, +limit: Nat, +bound: Nat,
           small: Z.Below(y,1n+limit), fits: Z.Below(Nat.add(x,limit),bound)) ->
  Z.Below(Nat.add(x,y),bound):
  A.le_below(Nat.add(x,y),Nat.add(x,limit),bound,
    %Equal.sym(Bool,Nat.is_le(Nat.add(x,y),Nat.add(x,limit)),True{},
      T.le(Nat.add(x,y),Nat.add(x,limit),T.shifted(x,y,limit,small))) : A.Truth(_)
    Unit{},fits)

def Assert(value: S.Value) -> Type:
  match value:
    case S.Good{S.Bit{b}}:
      A.Truth(b)
    case _:
      Empty

def below(+k: Nat, +x: Nat, ok: {S.bit(Bool.not(Z.high(k,x))) == S.bit(True{}) : S.Value}) ->
  Z.Below(x,Z.weight(k)):
  R.below(x,Z.weight(k),
    %Z.within(k,x) : A.Truth(_)
    %Equal.sym(S.Value,S.bit(Bool.not(Z.high(k,x))),S.bit(True{}),ok) : Assert(_)
    Unit{})

# Check the worst possible size once, then use any smaller contribution.
def limited(+k: Nat, +extra: Nat, +w: Nat, +x: Nat, +y: Nat, +limit: Nat,
            size: {Nat.add(extra,k) == w : Nat},
            small: Z.Below(y,1n+limit),
            ok: {S.bit(Bool.not(Z.high(k,Nat.add(x,limit)))) == S.bit(True{}) : S.Value}) ->
  {S.checked(S.safe(S.Plus{},w,x,y),S.sum(1n+w,x,y)) == S.word(Nat.add(x,y)) : S.Value}:
  +n = Nat.add(x,y)
  exact(w,x,y,C.twice(n,Z.weight(w),
    %size : Z.Below(n,Z.weight(_))
    widen(extra,k,n,factor(x,y,limit,Z.weight(k),small,below(k,Nat.add(x,limit),ok)))))
