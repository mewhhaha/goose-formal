import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Arithmetic.bend as D
import ./SignedOrder.bend as O
import ./Complement.bend as C
import ./Threshold.bend as T

# If each operand and the result is translated by h, one extra
# copy of h belongs on the result side of an addition.
def swap_middle(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  %B.associate(a,b,c) : {_ == Nat.add(b,Nat.add(a,c)) : Nat}
  %B.associate(b,a,c) : {Nat.add(Nat.add(a,b),c) == _ : Nat}
  %A.swap(a,b) : {Nat.add(Nat.add(a,b),c) == Nat.add(_,c) : Nat}
  {==}

def gather(+h: Nat, +x: Nat, +y: Nat) ->
  {Nat.add(Nat.add(h,x),Nat.add(h,y)) == Nat.add(h,Nat.add(h,Nat.add(x,y))) : Nat}:
  %swap_middle(x,h,y) : {Nat.add(Nat.add(h,x),Nat.add(h,y)) == Nat.add(h,_) : Nat}
  B.associate(h,x,Nat.add(h,y))

def shift(+k: Nat, +x: Nat, +y: Nat, +z: Nat,
          eq: R.Cong(Z.mask(1n+k),Nat.add(x,y),z)) ->
  R.Cong(Z.mask(1n+k),Nat.add(S.rank(k,x),S.rank(k,y)),Nat.add(Z.weight(k),S.rank(k,z))):
  +m = Z.mask(1n+k)
  +h = Z.weight(k)
  +a = S.rank(k,x)
  +b = S.rank(k,y)
  +c = S.rank(k,z)
  +s = Nat.add(Nat.add(h,x),Nat.add(h,y))
  +t = Nat.add(h,Nat.add(h,Nat.add(x,y)))
  +u = Nat.add(h,Nat.add(h,z))
  +v = Nat.add(h,c)
  R.join(m,Nat.add(a,b),s,v,
    R.sum(m,a,b,Nat.add(h,x),Nat.add(h,y),O.residue(k,x),O.residue(k,y)),
    R.join(m,s,t,v,R.lift(m,s,t,gather(h,x,y)),
      R.join(m,t,u,v,R.left(m,h,Nat.add(h,Nat.add(x,y)),Nat.add(h,z),R.left(m,h,Nat.add(x,y),z,eq)),
        R.left(m,h,Nat.add(h,z),c,R.flip(m,c,Nat.add(h,z),O.residue(k,z))))))

def pair(p: Bool, q: Bool, ok: A.Truth(Bool.and(p,q))) -> A.Truth(p) & A.Truth(q):
  match p:
    case True{}:
      (Unit{},ok)
    case False{}:
      match ok:

def at_most(+x: Nat, +y: Nat, ok: A.Truth(Nat.is_le(x,y))) -> Z.Below(x,1n+y):
  R.below(x,1n+y,
    %Equal.sym(Bool,Nat.is_lt(x,1n+y),Nat.is_le(x,y),Z.closed(x,y)) : A.Truth(_)
    ok)

# The hypotheses put the mathematical difference a-b in [0,2^(k+1)).
# It must be the same as any in-range, congruent candidate z.
def Solved(+m: Nat, a: Nat, +b: Nat, +z: Nat) -> Type:
  R.Cong(m,Nat.add(b,z),a) -> Z.Below(a,Nat.add(b,1n+m)) -> {Nat.add(b,z) == a : Nat}

def solve_bounded(+m: Nat, +a: Nat, +b: Nat, +z: Nat,
                  fit: Z.Below(z,1n+m), low: Z.Below(b,1n+a)) -> Solved(m,a,b,z):
  +d = Nat.sub(a,b)
  %O.restore(a,b,low) : Solved(m,_,b,z)
  eq => high =>
    %R.unique(m,z,d,fit,O.strip(b,d,1n+m,high),R.cancel(m,b,z,d,eq)) :
      {Nat.add(b,z) == Nat.add(b,_) : Nat}
    {==}

def solve(+k: Nat, +a: Nat, +b: Nat, +z: Nat,
          fit: Z.Below(z,Z.weight(1n+k)), eq: R.Cong(Z.mask(1n+k),Nat.add(b,z),a),
          limits: A.Truth(Nat.is_le(b,a)) & A.Truth(Nat.is_lt(a,Nat.add(b,Z.weight(1n+k))))) ->
  {Nat.add(b,z) == a : Nat}:
  (lo,hi) = limits
  +m = Z.mask(1n+k)
  +w = Nat.add(b,1n+m)
  solve_bounded(m,a,b,z,fit,at_most(b,a,lo))(eq,R.below(a,w,hi))

def solution(+k: Nat, +a: Nat, +b: Nat, +z: Nat, fit: Z.Below(z,Z.weight(1n+k)),
             eq: R.Cong(Z.mask(1n+k),Nat.add(b,z),a), ok: A.Truth(S.representable(k,a,b))) ->
  {Nat.add(b,z) == a : Nat}:
  solve(k,a,b,z,fit,eq,pair(Nat.is_le(b,a),Nat.is_lt(a,Nat.add(b,Z.weight(1n+k))),ok))

# An ordinal u denotes the signed integer u - 2^k. Moving all negative
# terms to the other side expresses ordinary integer equality in Nat.
def Equation(op: S.Math, k: Nat, u: Nat, v: Nat, w: Nat) -> Type:
  match op:
    case S.Plus{}:
      {Nat.add(Z.weight(k),w) == Nat.add(u,v) : Nat}
    case S.Minus{}:
      {Nat.add(v,w) == Nat.add(u,Z.weight(k)) : Nat}

law solve_test:
  for +op: S.Math
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for vx: Z.Below(x,Z.weight(1n+k))
  for vy: Z.Below(y,Z.weight(1n+k))
  for safe: A.Truth(S.test(op,k,S.rank(k,x),S.rank(k,y)))
  Equation(op,k,S.rank(k,x),S.rank(k,y),S.rank(k,S.result(op,1n+k,x,y)))

def solve_test(op,k,x,y,vx,vy,safe):
  match op:
    case S.Plus{}:
      +z = S.sum(1n+k,x,y)
      +a = Nat.add(S.rank(k,x),S.rank(k,y))
      +b = Z.weight(k)
      solution(k,a,b,S.rank(k,z),O.fits(k,z,D.fits(S.Plus{},1n+k,x,y,vx)),
        R.flip(Z.mask(1n+k),a,Nat.add(b,S.rank(k,z)),shift(k,x,y,z,D.added(1n+k,x,y))),safe)
    case S.Minus{}:
      +z = S.difference(1n+k,x,y)
      +a = S.rank(k,x)
      +b = S.rank(k,y)
      +h = Z.weight(k)
      solution(k,Nat.add(a,h),b,S.rank(k,z),O.fits(k,z,D.fits(S.Minus{},1n+k,x,y,vx)),
        %A.swap(h,a) : R.Cong(Z.mask(1n+k),Nat.add(b,S.rank(k,z)),_)
        shift(k,y,z,x,D.borrowed(1n+k,x,y,vy)),safe)

def weak(a: Nat, b: Nat) -> {Nat.is_le(a,Nat.add(a,b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i y:
      weak(i,y)

def possible(+k: Nat, +a: Nat, +b: Nat, +z: Nat,
             fit: Z.Below(z,Z.weight(1n+k)), eq: {Nat.add(b,z) == a : Nat}) ->
  {S.representable(k,a,b) == True{} : Bool}:
  %eq : {S.representable(k,_,b) == True{} : Bool}
  +m = Z.weight(1n+k)
  +lo = Nat.is_le(b,Nat.add(b,z))
  +hi = Nat.is_lt(Nat.add(b,z),Nat.add(b,m))
  %Equal.sym(Bool,lo,True{},weak(b,z)) : {Bool.and(_,hi) == True{} : Bool}
  R.smaller(Nat.add(b,z),Nat.add(b,m),A.offset_below(b,z,m,fit))

# Completeness considers every candidate rank in the signed interval,
# independently of the wrapping implementation or its result.
law complete:
  for +op: S.Math
  for +k: Nat
  for +u: Nat
  for +v: Nat
  for +w: Nat
  for fit: Z.Below(w,Z.weight(1n+k))
  for solution: Equation(op,k,u,v,w)
  {S.test(op,k,u,v) == True{} : Bool}

def complete(op,k,u,v,w,fit,solution):
  match op:
    case S.Plus{}:
      possible(k,Nat.add(u,v),Z.weight(k),w,fit,solution)
    case S.Minus{}:
      possible(k,Nat.add(u,Z.weight(k)),v,w,fit,solution)

def zero(+k: Nat) -> {S.rank(k,0n) == Z.weight(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      A.right_zero(Z.weight(1n+i))

def zero_rank(op: S.Math, +k: Nat, +u: Nat) -> Equation(op,k,u,Z.weight(k),u):
  match op:
    case S.Plus{}:
      A.swap(Z.weight(k),u)
    case S.Minus{}:
      A.swap(Z.weight(k),u)

def zero_equation(op: S.Math, +k: Nat, +u: Nat) ->
  Equation(op,k,u,S.rank(k,0n),u):
  %Equal.sym(Nat,S.rank(k,0n),Z.weight(k),zero(k)) : Equation(op,k,u,_,u)
  zero_rank(op,k,u)

# H+y < 2H <= (H+x)+H. Also H+x < 2H and H <= H+y, so
# (H+x)+H < (H+y)+2H. Both signed subtraction checks must pass.
def lower(+h: Nat, +x: Nat, +y: Nat, fit: Z.Below(y,h)) ->
  {Nat.is_le(Nat.add(h,y),Nat.add(Nat.add(h,x),h)) == True{} : Bool}:
  +u = Nat.add(h,x)
  %A.swap(h,u) : {Nat.is_le(Nat.add(h,y),_) == True{} : Bool}
  T.le(Nat.add(h,y),Nat.add(h,u),A.weaken(Nat.add(h,y),Nat.add(h,u),
    A.offset_below(h,y,u,A.room(y,h,x,fit))))

def nonnegative(+k: Nat, +x: Nat, +y: Nat,
                a: Z.Below(x,Z.weight(k)), b: Z.Below(y,Z.weight(k))) ->
  {S.test(S.Minus{},k,Nat.add(Z.weight(k),x),Nat.add(Z.weight(k),y)) == True{} : Bool}:
  +h = Z.weight(k)
  +u = Nat.add(h,x)
  +v = Nat.add(h,y)
  +m = Z.weight(1n+k)
  %Equal.sym(Bool,Nat.is_le(v,Nat.add(u,h)),True{},lower(h,x,y,b)) :
    {Bool.and(_,Nat.is_lt(Nat.add(u,h),Nat.add(v,m))) == True{} : Bool}
  T.ceiling(m,u,h,v,
    %O.halves(k) : Z.Below(u,_)
    A.offset_below(h,x,h,a),
    A.room(h,1n+h,y,R.self(h)))

def shortcut(+k: Nat, +x: Nat, +y: Nat, +sx: Bool, +sy: Bool,
             a: O.Half(sx,Z.weight(k),x), b: O.Half(sy,Z.weight(k),y)) ->
  {S.test(S.Minus{},k,S.offset(sx,Z.weight(k),x),S.offset(sy,Z.weight(k),y)) ==
   Bool.or(Bool.not(Bool.or(sx,sy)),
     S.test(S.Minus{},k,S.offset(sx,Z.weight(k),x),S.offset(sy,Z.weight(k),y))) : Bool}:
  match sx sy:
    case False{} False{}:
      nonnegative(k,x,y,a,b)
    case False{} True{}:
      {==}
    case True{} _:
      {==}

# For two nonnegative operands the rank sum is 2*h + (x+y).
# Its lower bound h is automatic. Removing the two common offsets
# from the strict upper bound leaves x+y < h.
def small_sum(+k: Nat, +x: Nat, +y: Nat) ->
  {S.test(S.Plus{},k,Nat.add(Z.weight(k),x),Nat.add(Z.weight(k),y)) ==
    Bool.not(Z.high(k,Nat.add(x,y))) : Bool}:
  +h = Z.weight(k)
  +s = Nat.add(x,y)
  +t = Nat.add(h,s)
  %Equal.sym(Nat,Nat.add(Nat.add(h,x),Nat.add(h,y)),Nat.add(h,t),gather(h,x,y)) :
    {S.representable(k,_,h) == Bool.not(Z.high(k,s)) : Bool}
  %Equal.sym(Bool,Nat.is_le(h,Nat.add(h,t)),True{},weak(h,t)) :
    {Bool.and(_,Nat.is_lt(Nat.add(h,t),Nat.add(h,Z.weight(1n+k)))) == Bool.not(Z.high(k,s)) : Bool}
  %Equal.sym(Cmp,Nat.cmp(Nat.add(h,t),Nat.add(h,Z.weight(1n+k))),Nat.cmp(t,Z.weight(1n+k)),
    O.translate(h,t,Z.weight(1n+k))) : {Cmp.is_lt(_) == Bool.not(Z.high(k,s)) : Bool}
  %O.halves(k) : {Nat.is_lt(t,_) == Bool.not(Z.high(k,s)) : Bool}
  %Equal.sym(Cmp,Nat.cmp(t,Nat.add(h,h)),Nat.cmp(s,h),O.translate(h,s,h)) :
    {Cmp.is_lt(_) == Bool.not(Z.high(k,s)) : Bool}
  Equal.sym(Bool,Bool.not(Z.high(k,s)),Nat.is_lt(s,h),Z.within(k,s))

def plus_shortcut(+k: Nat, +x: Nat, +y: Nat, +sx: Bool, +sy: Bool) ->
  {S.test(S.Plus{},k,S.offset(sx,Z.weight(k),x),S.offset(sy,Z.weight(k),y)) ==
   Bool.pick(Bool,Bool.or(sx,sy),
     S.test(S.Plus{},k,S.offset(sx,Z.weight(k),x),S.offset(sy,Z.weight(k),y)),
     Bool.not(Z.high(k,Nat.add(x,y)))) : Bool}:
  match sx sy:
    case False{} False{}: small_sum(k,x,y)
    case False{} True{}: {==}
    case True{} _: {==}

def quick(op: S.Math, +k: Nat, +x: Nat, +y: Nat) ->
  {S.test(op,k,S.rank(k,x),S.rank(k,y)) == S.nonzero(op,k,x,y) : Bool}:
  match op:
    case S.Plus{}:
      plus_shortcut(k,x,y,Z.high(k,x),Z.high(k,y))
    case S.Minus{}:
      shortcut(k,x,y,Z.high(k,x),Z.high(k,y),O.sign(k,x),O.sign(k,y))

def guarded(+op: S.Math, +k: Nat, +y: Nat, +x: Nat, vx: Z.Below(x,Z.weight(1n+k))) ->
  {S.test(op,k,S.rank(k,x),S.rank(k,y)) == S.safe(op,k,x,y) : Bool}:
  match y x:
    case 0n v:
      +v = v
      +u = S.rank(k,v)
      complete(op,k,u,S.rank(k,0n),u,O.fits(k,v,vx),zero_equation(op,k,u))
    case 1n+j 0n:
      quick(op,k,0n,1n+j)
    case 1n+j 1n+i:
      quick(op,k,1n+i,1n+j)

law correct:
  for +op: S.Math
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for vx: Z.Below(x,Z.weight(1n+k))
  {S.test(op,k,S.rank(k,x),S.rank(k,y)) == S.safe(op,k,x,y) : Bool}

def correct(op,k,x,y,vx):
  guarded(op,k,y,x,vx)

def verified(+op: S.Math, +k: Nat, +x: Nat, +y: Nat,
             valid: Z.Below(x,Z.weight(1n+k)) & Z.Below(x,Z.weight(1n+k)),
             vy: Z.Below(y,Z.weight(1n+k)), safe: A.Truth(S.safe(op,k,x,y))) ->
  Equation(op,k,S.rank(k,x),S.rank(k,y),S.rank(k,S.result(op,1n+k,x,y))):
  (vx,p) = valid
  solve_test(op,k,x,y,vx,vy,
    %Equal.sym(Bool,S.test(op,k,S.rank(k,x),S.rank(k,y)),S.safe(op,k,x,y),correct(op,k,x,y,p)) :
      A.Truth(_)
    safe)

law sound:
  for +op: S.Math
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for vx: Z.Below(x,Z.weight(1n+k))
  for vy: Z.Below(y,Z.weight(1n+k))
  for safe: A.Truth(S.safe(op,k,x,y))
  Equation(op,k,S.rank(k,x),S.rank(k,y),S.rank(k,S.result(op,1n+k,x,y)))

def sound(op,k,x,y,vx,vy,safe):
  verified(op,k,x,y,C.twice(x,Z.weight(1n+k),vx),vy,safe)

# Conversion for a compressed signed literal on the left. No hypothesis
# on the right operand is needed to relate the two evaluations.
def literal_result(op: S.Math, n: Nat, sign: Bool, bits: Nat, y: Nat) ->
  {S.bound_result(op,n,sign,bits,y) == S.result(op,n,B.boundary(sign,bits),y) : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+j:
      {==}

def literal_safe(op: S.Math, k: Nat, sign: Bool, bits: Nat, y: Nat) ->
  {S.bound_safe(op,k,sign,bits,y) == S.safe(op,k,B.boundary(sign,bits),y) : Bool}:
  match y:
    case 0n:
      {==}
    case 1n+j:
      {==}
