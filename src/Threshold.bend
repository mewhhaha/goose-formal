import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Residue.bend as R
import ./SignedOrder.bend as O

# A test of 0 <= u + l - r < 2^(k+1) can be decided by comparing
# the first rank u against a single threshold. l and r are the two
# nonnegative components of the signed increment.
def test(+k: Nat, u: Nat, l: Nat, r: Nat) -> Bool:
  S.representable(k,Nat.add(u,l),r)

def le(+x: Nat, +y: Nat, fit: Z.Below(x,1n+y)) -> {Nat.is_le(x,y) == True{} : Bool}:
  %Z.closed(x,y) : {_ == True{} : Bool}
  R.smaller(x,1n+y,fit)

def grow(n: Nat, a: Nat, b: Nat, valid: Z.Below(n,a), ok: Z.Below(a,1n+b)) -> Z.Below(n,b):
  match n a b:
    case 0n 0n _:
      match valid:
    case 1n+i 0n _:
      match valid:
    case _ 1n 0n:
      match ok:
    case _ 2n+j 0n:
      match ok:
    case 0n 1n+j 1n+t:
      Unit{}
    case 1n+i 1n+j 1n+t:
      grow(i,j,t,valid,ok)

def shifted(+pad: Nat, +x: Nat, +y: Nat, fit: Z.Below(x,1n+y)) ->
  Z.Below(Nat.add(pad,x),1n+Nat.add(pad,y)):
  %A.right_succ(pad,y) : Z.Below(Nat.add(pad,x),_)
  A.offset_below(pad,x,1n+y,fit)

def floor(+u: Nat, +l: Nat, +r: Nat, direction: Z.Below(r,1n+l)) ->
  {Nat.is_le(r,Nat.add(u,l)) == True{} : Bool}:
  %A.swap(l,u) : {Nat.is_le(r,_) == True{} : Bool}
  le(r,Nat.add(l,u),A.room(r,1n+l,u,direction))

def ceiling(+m: Nat, +u: Nat, +l: Nat, +r: Nat, small: Z.Below(u,m), direction: Z.Below(l,1n+r)) ->
  {Nat.is_lt(Nat.add(u,l),Nat.add(r,m)) == True{} : Bool}:
  %A.swap(l,u) : {Nat.is_lt(_,Nat.add(r,m)) == True{} : Bool}
  R.smaller(Nat.add(l,u),Nat.add(r,m),
    grow(Nat.add(l,u),Nat.add(l,m),Nat.add(r,m),A.offset_below(l,u,m,small),
      %A.swap(m,l) : Z.Below(_,1n+Nat.add(r,m))
      %A.swap(m,r) : Z.Below(Nat.add(m,l),1n+_)
      shifted(m,l,r,direction)))

def both(+a: Bool, +b: Bool, p: {a == True{} : Bool}, q: {b == True{} : Bool}) ->
  {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},p) : {Bool.and(_,b) == True{} : Bool}
  q

def upper_safe(+k: Nat, +l: Nat, +r: Nat, fit: Z.Below(l,Z.weight(1n+k)), direction: Z.Below(r,1n+l)) ->
  {test(k,Z.mask(1n+k),r,l) == True{} : Bool}:
  +m = Z.mask(1n+k)
  +a = Nat.add(m,r)
  both(Nat.is_le(l,a),Nat.is_lt(a,Nat.add(l,1n+m)),
    le(l,a,A.room(l,1n+m,r,fit)),ceiling(1n+m,m,r,l,R.self(m),direction))

def lower_safe(+k: Nat, +l: Nat, +r: Nat, fit: Z.Below(r,Z.weight(1n+k)), direction: Z.Below(l,1n+r)) ->
  {test(k,0n,r,l) == True{} : Bool}:
  +m = Z.weight(1n+k)
  both(Nat.is_le(l,r),Nat.is_lt(r,Nat.add(l,m)),le(l,r,direction),
    %A.swap(m,l) : {Nat.is_lt(r,_) == True{} : Bool}
    R.smaller(r,Nat.add(m,l),A.room(r,m,l,fit)))

def stationary(+k: Nat, +u: Nat, +l: Nat, fit: Z.Below(u,Z.weight(1n+k))) ->
  {test(k,u,l,l) == True{} : Bool}:
  +m = Z.weight(1n+k)
  +a = Nat.add(u,l)
  both(Nat.is_le(l,a),Nat.is_lt(a,Nat.add(l,m)),
    floor(u,l,l,R.self(l)),ceiling(m,u,l,l,fit,R.self(l)))

def reverse(a: Nat, b: Nat) -> {Nat.is_ge(a,b) == Nat.is_le(b,a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i 0n:
      {==}
    case 1n+i 1n+j:
      reverse(i,j)

def right(+b: Bool) -> {b == Bool.and(b,True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The endpoint z is calculated with the opposite operation. Its
# equation, rather than a subtraction on naturals, determines the
# threshold. This accounts for both extreme values of the second word.
law upper:
  for +k: Nat
  for +u: Nat
  for +l: Nat
  for +r: Nat
  for +z: Nat
  for direction: Z.Below(r,1n+l)
  for eq: {Nat.add(l,z) == Nat.add(Z.mask(1n+k),r) : Nat}
  {Nat.is_le(u,z) == test(k,u,l,r) : Bool}

def upper(k,u,l,r,z,direction,eq):
  +m = Z.mask(1n+k)
  +a = Nat.add(u,l)
  +b = Nat.add(m,r)
  %O.translate(l,u,z) : {Cmp.is_le(_) == test(k,u,l,r) : Bool}
  %A.swap(u,l) : {Nat.is_le(_,Nat.add(l,z)) == test(k,u,l,r) : Bool}
  %Equal.sym(Nat,Nat.add(l,z),b,eq) : {Nat.is_le(a,_) == test(k,u,l,r) : Bool}
  %Equal.sym(Bool,Nat.is_le(r,a),True{},floor(u,l,r,direction)) :
    {Nat.is_le(a,b) == Bool.and(_,Nat.is_lt(a,Nat.add(r,1n+m))) : Bool}
  %A.swap(1n+m,r) : {Nat.is_le(a,b) == Nat.is_lt(a,_) : Bool}
  Equal.sym(Bool,Nat.is_lt(a,1n+b),Nat.is_le(a,b),Z.closed(a,b))

law lower:
  for +k: Nat
  for +u: Nat
  for +l: Nat
  for +r: Nat
  for +z: Nat
  for fit: Z.Below(u,Z.weight(1n+k))
  for direction: Z.Below(l,1n+r)
  for eq: {Nat.add(l,z) == r : Nat}
  {Nat.is_ge(u,z) == test(k,u,l,r) : Bool}

def lower(k,u,l,r,z,fit,direction,eq):
  +m = Z.weight(1n+k)
  +a = Nat.add(u,l)
  %O.translate(l,u,z) : {Cmp.is_ge(_) == test(k,u,l,r) : Bool}
  %A.swap(u,l) : {Nat.is_ge(_,Nat.add(l,z)) == test(k,u,l,r) : Bool}
  %Equal.sym(Nat,Nat.add(l,z),r,eq) : {Nat.is_ge(a,_) == test(k,u,l,r) : Bool}
  %Equal.sym(Bool,Nat.is_lt(a,Nat.add(r,m)),True{},ceiling(m,u,l,r,fit,direction)) :
    {Nat.is_ge(a,r) == Bool.and(Nat.is_le(r,a),_) : Bool}
  %Equal.sym(Bool,Nat.is_ge(a,r),Nat.is_le(r,a),reverse(a,r)) :
    {_ == Bool.and(Nat.is_le(r,a),True{}) : Bool}
  right(Nat.is_le(r,a))
