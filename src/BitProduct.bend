import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./CarrySum.bend as C
import ./Grid.bend as G
import ./Hash.bend as H
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The state represents r + x*y modulo 2^w. Taking the low bit of y
# transfers exactly one x into r if that bit is set. Truncating the
# doubled x cannot affect the low w bits of the remaining product.
def scale(+w: Nat,t: Nat,+y: Nat) ->
  R.Cong(Z.mask(w),Nat.mul(B.low(w,y),t),Nat.mul(y,t)):
  match t:
    case 0n:
      +x = B.low(w,y)
      +m = Z.mask(w)
      %Equal.sym(Nat,Nat.mul(x,0n),0n,G.none(x)) : R.Cong(m,_,Nat.mul(y,0n))
      %Equal.sym(Nat,Nat.mul(y,0n),0n,G.none(y)) : R.Cong(m,0n,_)
      {==}
    case 1n+ +k:
      +x = B.low(w,y)
      +m = Z.mask(w)
      %Equal.sym(Nat,Nat.mul(x,1n+k),Nat.add(x,Nat.mul(x,k)),G.grow(x,k)) :
        R.Cong(m,_,Nat.mul(y,1n+k))
      %Equal.sym(Nat,Nat.mul(y,1n+k),Nat.add(y,Nat.mul(y,k)),G.grow(y,k)) :
        R.Cong(m,Nat.add(x,Nat.mul(x,k)),_)
      R.sum(m,x,Nat.mul(x,k),y,Nat.mul(y,k),R.flip(m,y,x,C.narrow(w,y)),scale(w,k,y))

def double(+x: Nat,+t: Nat) ->
  {Nat.mul(Z.twice(x),t) == Nat.mul(x,Z.twice(t)) : Nat}:
  %G.shuffle(x,t,2n) : {_ == Nat.mul(x,Z.twice(t)) : Nat}
  G.product(x,t,2n)

def shifted(+w: Nat,+x: Nat,+t: Nat) ->
  R.Cong(Z.mask(w),Nat.mul(B.low(w,Z.twice(x)),t),Nat.mul(x,Z.twice(t))):
  +m = Z.mask(w)
  +d = Z.twice(x)
  +v = B.low(w,d)
  %double(x,t) : R.Cong(m,Nat.mul(v,t),_)
  scale(w,t,d)

def moved(w: Nat,b: Bool,x: Nat,+r: Nat) -> Nat:
  Bool.pick(Nat,b,S.sum(w,r,x),r)

def column(+w: Nat,b: Bool,+x: Nat,+t: Nat,+r: Nat) ->
  R.Cong(Z.mask(w),Nat.add(moved(w,b,x,r),Nat.mul(B.low(w,Z.twice(x)),t)),
                      Nat.add(r,Nat.mul(x,B.push(b,t)))):
  match b:
    case False{}:
      R.left(Z.mask(w),r,Nat.mul(B.low(w,Z.twice(x)),t),Nat.mul(x,Z.twice(t)),shifted(w,x,t))
    case True{}:
      +m = Z.mask(w)
      +d = Nat.mul(B.low(w,Z.twice(x)),t)
      +p = Nat.mul(x,Z.twice(t))
      %Equal.sym(Nat,Nat.mul(x,1n+Z.twice(t)),Nat.add(x,p),G.grow(x,Z.twice(t))) :
        R.Cong(m,Nat.add(S.sum(w,r,x),d),Nat.add(r,_))
      %B.associate(r,x,p) : R.Cong(m,Nat.add(S.sum(w,r,x),d),_)
      R.sum(m,S.sum(w,r,x),d,Nat.add(r,x),p,
            R.flip(m,Nat.add(r,x),S.sum(w,r,x),D.added(w,r,x)),shifted(w,x,t))

def value(w: Nat,r: Nat,x: Nat,y: Nat) -> Nat:
  S.sum(w,r,Nat.mul(x,y))

def step(+w: Nat,+x: Nat,+y: Nat,+r: Nat) ->
  {value(w,moved(w,B.odd(y),x,r),B.low(w,Z.twice(x)),B.half(y)) == value(w,r,x,y) : Nat}:
  +u = moved(w,B.odd(y),x,r)
  +d = Nat.mul(B.low(w,Z.twice(x)),B.half(y))
  %Equal.sym(Nat,S.sum(w,u,d),Nat.mod(Nat.add(u,d),Z.weight(w)),D.addition(w,u,d)) :
    {_ == value(w,r,x,y) : Nat}
  %Equal.sym(Nat,value(w,r,x,y),Nat.mod(Nat.add(r,Nat.mul(x,y)),Z.weight(w)),D.addition(w,r,Nat.mul(x,y))) :
    {Nat.mod(Nat.add(u,d),Z.weight(w)) == _ : Nat}
  %B.unwind(y) : R.Cong(Z.mask(w),Nat.add(u,d),Nat.add(r,Nat.mul(x,_)))
  column(w,B.odd(y),x,B.half(y),r)

def zero(+w: Nat,+x: Nat,+r: Nat,fit: Z.Below(r,Z.weight(w))) ->
  {r == value(w,r,x,0n) : Nat}:
  %Equal.sym(Nat,Nat.mul(x,0n),0n,G.none(x)) : {r == S.sum(w,r,_) : Nat}
  C.stopped(w,r,fit)

def initial(+w: Nat,+x: Nat,+y: Nat) ->
  {value(w,0n,x,y) == S.multiply(w,x,y) : Nat}:
  %Equal.sym(Nat,S.multiply(w,x,y),Nat.mod(Nat.mul(x,y),Z.weight(w)),H.product(w,x,y)) :
    {value(w,0n,x,y) == _ : Nat}
  D.addition(w,0n,Nat.mul(x,y))
