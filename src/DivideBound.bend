import Base
import ./SignedGroups.bend as J
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Semantics.bend as S
import ./Threshold.bend as T
import ./Bits.bend as B
import ./Complement.bend as C
import ./Edges.bend as E
import ./Product.bend as P
import ./Positive.bend as V
import ./Residue.bend as R
import ./Division.bend as D
import ./Literal.bend as L
import ./Grid.bend as G
import ./Remainder.bend as H
import ./RootNumber.bend as N

# Relate the exact product test to a bound on either factor.
# A negative product admits the extra magnitude 2^k.
def limit(+k: Nat,+neg: Bool,+x: Nat) ->
  {P.range(k,neg,x) == Nat.is_le(x,E.edge(neg,k)) : Bool}:
  match neg:
    case True{}:
      %Equal.sym(Bool,Bool.not(Nat.is_ge(x,1n+Z.weight(k))),Nat.is_lt(x,1n+Z.weight(k)),
        Z.reverse(Nat.cmp(x,1n+Z.weight(k)))) : {_ == Nat.is_le(x,Z.weight(k)) : Bool}
      Z.closed(x,Z.weight(k))
    case False{}:
      %Equal.sym(Bool,Bool.not(Nat.is_ge(x,Z.weight(k))),Nat.is_lt(x,Z.weight(k)),
        Z.reverse(Nat.cmp(x,Z.weight(k)))) : {_ == Nat.is_le(x,Z.mask(k)) : Bool}
      Z.closed(x,Z.mask(k))

def threshold(+k: Nat,+neg: Bool,+x: Nat,+m: Nat) ->
  {P.range(k,neg,Nat.mul(x,1n+m)) == Nat.is_le(x,Nat.div(E.edge(neg,k),1n+m)) : Bool}:
  +room = E.edge(neg,k)
  %L.bound(m,room,x,D.magnitude(room,m)) :
    {P.range(k,neg,Nat.mul(x,1n+m)) == _ : Bool}
  limit(k,neg,Nat.mul(x,1n+m))

# The quotient is never larger than the dividend. Rewrite the
# magnitude identity as n = remainder + (q + q*m).
def smaller(+n: Nat,+m: Nat,+q: Nat,+r: Nat,identity: {n == D.total(m,q,r) : Nat}) ->
  Z.Below(q,1n+n):
  +rest = Nat.mul(q,m)
  A.first_addend(q,rest,1n+n,A.second_addend(r,Nat.add(q,rest),1n+n,
    %G.grow(q,m) : Z.Below(Nat.add(r,_),1n+n)
    %identity : Z.Below(_,1n+n)
    R.self(n)))

def bounded(+n: Nat,+m: Nat,
            split: {n == D.total(m,Nat.div(n,1n+m),Nat.mod(n,1n+m)) : Nat} &
                   Z.Below(Nat.mod(n,1n+m),1n+m)) ->
  Z.Below(Nat.div(n,1n+m),1n+n):
  (eq,_) = split
  smaller(n,m,Nat.div(n,1n+m),Nat.mod(n,1n+m),eq)

def quotient(+n: Nat,+m: Nat) -> Z.Below(Nat.div(n,1n+m),1n+n):
  bounded(n,m,D.magnitude(n,m))

def top(+k: Nat,neg: Bool,+m: Nat) ->
  Z.Below(Nat.div(E.edge(neg,k),1n+m),1n+Z.weight(k)):
  match neg:
    case False{}: A.weaken(Nat.div(Z.mask(k),1n+m),Z.weight(k),quotient(Z.mask(k),m))
    case True{}: quotient(Z.weight(k),m)

def upper(+k: Nat,+x: Nat,+m: Nat) ->
  {Cmp.is_le(Z.order(False{},Z.high(k,Nat.div(Z.mask(k),1n+m)),x,Nat.div(Z.mask(k),1n+m))) ==
   P.range(k,False{},Nat.mul(x,1n+m)) : Bool}:
  +q = Nat.div(Z.mask(k),1n+m)
  %Equal.sym(Bool,Z.high(k,q),False{},H.small(k,q,quotient(Z.mask(k),m))) :
    {Cmp.is_le(Z.order(False{},_,x,q)) == P.range(k,False{},Nat.mul(x,1n+m)) : Bool}
  Equal.sym(Bool,P.range(k,False{},Nat.mul(x,1n+m)),Nat.is_le(x,q),threshold(k,False{},x,m))

# Subtracting a positive q <= 2^k from a full period sets the sign
# bit, including the endpoint where the result is the minimum.
def high(+k: Nat,+m: Nat,pair: Z.Below(m,Z.weight(k)) & Z.Below(m,Z.weight(k))) ->
  {Z.high(k,Nat.sub(Z.weight(1n+k),1n+m)) == True{} : Bool}:
  (p,q) = pair
  +h = Z.weight(k)
  +w = Z.weight(1n+k)
  +v = Nat.sub(w,1n+m)
  H.large(k,v,O.strip(1n+m,h,1n+v,
    %Equal.sym(Nat,Nat.add(1n+m,1n+v),1n+Nat.add(1n+m,v),A.right_succ(1n+m,v)) :
      Z.Below(Nat.add(1n+m,h),_)
    %Equal.sym(Nat,Nat.add(1n+m,v),w,O.restore(w,1n+m,V.extend(k,m,p))) :
      Z.Below(Nat.add(1n+m,h),1n+_)
    %O.halves(k) : Z.Below(Nat.add(1n+m,h),1n+_)
    %A.swap(h,1n+m) : Z.Below(_,1n+Nat.add(h,h))
    T.shifted(h,1n+m,h,q)))

def reverse(+w: Nat,+x: Nat,+q: Nat,valid: Z.Below(x,w),fit: Z.Below(q,1n+w)) ->
  {Nat.is_ge(x,Nat.sub(w,q)) == Nat.is_le(Nat.sub(w,x),q) : Bool}:
  +a = Nat.sub(w,x)
  +b = Nat.sub(w,q)
  %Equal.sym(Bool,Nat.is_ge(x,b),Nat.is_le(b,x),T.reverse(x,b)) :
    {_ == Nat.is_le(a,q) : Bool}
  %L.cancel(q,b,x) : {_ == Nat.is_le(a,q) : Bool}
  %Equal.sym(Nat,Nat.add(q,b),w,O.restore(w,q,fit)) :
    {Nat.is_le(_,Nat.add(q,x)) == Nat.is_le(a,q) : Bool}
  %A.swap(x,q) : {Nat.is_le(w,_) == Nat.is_le(a,q) : Bool}
  %O.restore(w,x,A.weaken(x,w,valid)) :
    {Nat.is_le(_,Nat.add(x,q)) == Nat.is_le(a,q) : Bool}
  L.cancel(x,a,q)

def negative(+k: Nat,+x: Nat,+m: Nat,valid: Z.Below(x,Z.weight(1n+k)),
             bounds: Z.Below(m,Z.weight(k)) & Z.Below(m,Z.weight(k))) ->
  {Cmp.is_ge(Z.order(True{},Z.high(k,Nat.sub(Z.weight(1n+k),1n+m)),x,Nat.sub(Z.weight(1n+k),1n+m))) ==
   Nat.is_le(Nat.sub(Z.weight(1n+k),x),1n+m) : Bool}:
  (p,q) = bounds
  +w = Z.weight(1n+k)
  +v = Nat.sub(w,1n+m)
  %Equal.sym(Bool,Z.high(k,v),True{},high(k,m,C.twice(m,Z.weight(k),p))) :
    {Cmp.is_ge(Z.order(True{},_,x,v)) == Nat.is_le(Nat.sub(w,x),1n+m) : Bool}
  reverse(w,x,1n+m,valid,V.extend(k,m,q))

def encoded(+k: Nat,+x: Nat,+q: Nat,valid: Z.Below(x,Z.weight(1n+k)),fit: Z.Below(q,1n+Z.weight(k))) ->
  {Cmp.is_ge(Z.order(True{},Z.high(k,S.signed_bits(1n+k,True{},q)),x,S.signed_bits(1n+k,True{},q))) ==
   Nat.is_le(Nat.sub(Z.weight(1n+k),x),q) : Bool}:
  match q:
    case 0n:
      +w = Z.mask(1n+k)
      %Equal.sym(Bool,Z.high(k,0n),False{},J.none(k)) :
        {Cmp.is_ge(Z.order(True{},_,x,0n)) == Nat.is_le(Nat.sub(1n+w,x),0n) : Bool}
      %Equal.sym(Nat,Nat.sub(1n+w,x),1n+Nat.sub(w,x),N.next(w,x,valid)) :
        {False{} == Nat.is_le(_,0n) : Bool}
      {==}
    case 1n++m: negative(k,x,m,valid,C.twice(m,Z.weight(k),fit))

def lower(+k: Nat,+neg: Bool,+x: Nat,+m: Nat,valid: Z.Below(x,Z.weight(1n+k))) ->
  {Cmp.is_ge(Z.order(True{},Z.high(k,S.signed_bits(1n+k,True{},Nat.div(E.edge(neg,k),1n+m))),
             x,S.signed_bits(1n+k,True{},Nat.div(E.edge(neg,k),1n+m)))) ==
   P.range(k,neg,Nat.mul(Nat.sub(Z.weight(1n+k),x),1n+m)) : Bool}:
  +q = Nat.div(E.edge(neg,k),1n+m)
  +a = Nat.sub(Z.weight(1n+k),x)
  +v = S.signed_bits(1n+k,True{},q)
  %Equal.sym(Bool,P.range(k,neg,Nat.mul(a,1n+m)),Nat.is_le(a,q),threshold(k,neg,a,m)) :
    {Cmp.is_ge(Z.order(True{},Z.high(k,v),x,v)) == _ : Bool}
  encoded(k,x,q,valid,top(k,neg,m))
