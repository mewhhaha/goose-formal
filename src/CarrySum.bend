import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./BitmapChange.bend as C
import ./CarryRounds.bend as T
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# In one column the exclusive bit stays here and the simultaneous
# bit moves one column left. Higher columns may already contain carries.
def together(+x: Nat,+y: Nat,+z: Nat,+t: Nat,
             same: {Nat.add(z,Z.twice(t)) == Nat.add(x,y) : Nat}) ->
  {Nat.add(Z.twice(z),Z.twice(Z.twice(t))) == Nat.add(Z.twice(x),Z.twice(y)) : Nat}:
  +u = Z.twice(x)
  +v = Z.twice(y)
  +w = Z.twice(z)
  +c = Z.twice(Z.twice(t))
  %B.twice_add(z,Z.twice(t)) : {_ == Nat.add(u,v) : Nat}
  %B.twice_add(x,y) : {Z.twice(Nat.add(z,Z.twice(t))) == _ : Nat}
  %same : {Z.twice(Nat.add(z,Z.twice(t))) == Z.twice(_) : Nat}
  {==}

def column(+a: Bool,+b: Bool,+x: Nat,+y: Nat,+z: Nat,+t: Nat,
           same: {Nat.add(z,Z.twice(t)) == Nat.add(x,y) : Nat}) ->
  {Nat.add(B.push(Bool.xor(b,a),z),Z.twice(B.push(Bool.and(b,a),t))) ==
   Nat.add(B.push(a,x),B.push(b,y)) : Nat}:
  match a b:
    case False{} False{}: together(x,y,z,t,same)
    case True{} False{}:
      +w = Z.twice(z)
      +c = Z.twice(Z.twice(t))
      %together(x,y,z,t,same) : {1n+Nat.add(w,c) == 1n+_ : Nat}
      {==}
    case False{} True{}:
      +w = Z.twice(z)
      +c = Z.twice(Z.twice(t))
      +u = Z.twice(x)
      +v = Z.twice(y)
      %Equal.sym(Nat,Nat.add(u,1n+v),1n+Nat.add(u,v),A.right_succ(u,v)) :
        {1n+Nat.add(w,c) == _ : Nat}
      %together(x,y,z,t,same) : {1n+Nat.add(w,c) == 1n+_ : Nat}
      {==}
    case True{} True{}:
      +w = Z.twice(z)
      +c = Z.twice(Z.twice(t))
      +u = Z.twice(x)
      +v = Z.twice(y)
      %Equal.sym(Nat,Nat.add(w,2n+c),1n+Nat.add(w,1n+c),A.right_succ(w,1n+c)) :
        {_ == 1n+Nat.add(u,1n+v) : Nat}
      %Equal.sym(Nat,Nat.add(w,1n+c),1n+Nat.add(w,c),A.right_succ(w,c)) :
        {1n+_ == 1n+Nat.add(u,1n+v) : Nat}
      %Equal.sym(Nat,Nat.add(u,1n+v),1n+Nat.add(u,v),A.right_succ(u,v)) :
        {2n+Nat.add(w,c) == 1n+_ : Nat}
      %together(x,y,z,t,same) : {2n+Nat.add(w,c) == 2n+_ : Nat}
      {==}

def mask_step(+n: Nat,+x: Nat,+y: Nat) ->
  {B.push(Bool.and(B.odd(y),B.odd(x)),B.masked(n,B.half(x),B.half(y))) == B.masked(1n+n,x,y) : Nat}:
  match y:
    case 0n: Equal.sym(Nat,0n,Z.twice(B.masked(n,B.half(x),0n)),B.clear(n,B.half(x)))
    case 1n+t: {==}

def split(n: Nat,+x: Nat,+y: Nat) ->
  {Nat.add(B.exclusive_bits(n,x,y),Z.twice(B.masked(n,x,y))) ==
   Nat.add(B.low(n,x),B.low(n,y)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +u = B.half(x)
      +v = B.half(y)
      +z = B.exclusive_bits(k,u,v)
      +t = B.masked(k,u,v)
      +r = B.exclusive_bits(1n+k,x,y)
      +s = B.push(Bool.and(B.odd(y),B.odd(x)),t)
      %mask_step(k,x,y) : {Nat.add(r,Z.twice(_)) == Nat.add(B.low(1n+k,x),B.low(1n+k,y)) : Nat}
      %B.low_step(k,x) : {Nat.add(r,Z.twice(s)) == Nat.add(_,B.low(1n+k,y)) : Nat}
      %B.low_step(k,y) : {Nat.add(r,Z.twice(s)) == Nat.add(B.push(B.odd(x),B.low(k,u)),_) : Nat}
      column(B.odd(x),B.odd(y),B.low(k,u),B.low(k,v),z,t,split(k,u,v))

def unroll(+n: Nat,+x: Nat,+y: Nat) -> {B.exclusive_bits(n,x,y) == B.exclusive(n,x,y) : Nat}:
  match y:
    case 0n: {==}
    case 1n+t: {==}

def digit(b: Bool,+x: Nat,+n: Nat,fit: Z.Below(x,Z.weight(n))) ->
  Z.Below(B.push(b,x),Z.weight(1n+n)):
  match b:
    case True{}: B.doubled(x,Z.mask(n),fit)
    case False{}: B.lower(Z.twice(x),Z.weight(1n+n),B.doubled(x,Z.mask(n),fit))

def fits(n: Nat,+x: Nat,+y: Nat) -> Z.Below(B.exclusive_bits(n,x,y),Z.weight(n)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      digit(Bool.xor(B.odd(y),B.odd(x)),B.exclusive_bits(k,B.half(x),B.half(y)),k,fits(k,B.half(x),B.half(y)))

# Discarding the high columns changes a sum by a multiple of 2^n.
def empty(n: Nat) -> {B.shift(n,0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %empty(k) : {Z.twice(B.shift(k,0n)) == Z.twice(_) : Nat}
      {==}

def multiple(+n: Nat,h: Nat) -> R.Cong(Z.mask(n),B.shift(n,h),0n):
  match h:
    case 0n: R.lift(Z.mask(n),B.shift(n,0n),0n,empty(n))
    case 1n+ +i:
      +m = Z.mask(n)
      +add = Nat.add(B.shift(n,1n),B.shift(n,i))
      R.join(m,B.shift(n,1n+i),add,0n,
        R.lift(m,B.shift(n,1n+i),add,B.shift_sum(n,1n,i)),
        R.sum(m,B.shift(n,1n),B.shift(n,i),0n,0n,
          R.join(m,B.shift(n,1n),Z.weight(n),0n,
            R.lift(m,B.shift(n,1n),Z.weight(n),B.unit_weight(n)),R.period(m)),
          multiple(n,i)))

def narrow(+n: Nat,+x: Nat) -> R.Cong(Z.mask(n),x,B.low(n,x)):
  +m = Z.mask(n)
  +a = B.low(n,x)
  +b = B.high(n,x)
  +z = B.join(n,a,b)
  %C.whole(n,x) : R.Cong(m,_,a)
  R.join(m,z,Nat.add(a,0n),a,
    R.left(m,a,B.shift(n,b),0n,multiple(n,b)),R.lift(m,Nat.add(a,0n),a,A.right_zero(a)))

def round(+n: Nat,+x: Nat,+y: Nat) ->
  {S.sum(n,B.exclusive(n,x,y),B.low(n,Z.twice(B.masked(n,x,y)))) == S.sum(n,x,y) : Nat}:
  +m = Z.mask(n)
  +a = B.exclusive(n,x,y)
  +b = Z.twice(B.masked(n,x,y))
  +r = B.low(n,b)
  +p = Nat.add(a,b)
  +q = Nat.add(B.low(n,x),B.low(n,y))
  %Equal.sym(Nat,S.sum(n,a,r),Nat.mod(Nat.add(a,r),1n+m),D.addition(n,a,r)) :
    {_ == S.sum(n,x,y) : Nat}
  %Equal.sym(Nat,S.sum(n,x,y),Nat.mod(Nat.add(x,y),1n+m),D.addition(n,x,y)) :
    {Nat.mod(Nat.add(a,r),1n+m) == _ : Nat}
  R.join(m,Nat.add(a,r),p,Nat.add(x,y),
    R.left(m,a,r,b,R.flip(m,b,r,narrow(n,b))),
    R.join(m,p,q,Nat.add(x,y),
      R.lift(m,p,q,%unroll(n,x,y) : {Nat.add(_,b) == q : Nat}
        split(n,x,y)),
      R.flip(m,Nat.add(x,y),q,R.sum(m,x,y,B.low(n,x),B.low(n,y),narrow(n,x),narrow(n,y)))))

def stopped(+n: Nat,+x: Nat,fit: Z.Below(x,Z.weight(n))) ->
  {x == S.sum(n,x,0n) : Nat}:
  +m = Z.weight(n)
  %Equal.sym(Nat,S.sum(n,x,0n),Nat.mod(Nat.add(x,0n),m),D.addition(n,x,0n)) :
    {x == _ : Nat}
  %Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x)) : {x == Nat.mod(_,m) : Nat}
  Equal.sym(Nat,Nat.mod(x,m),x,R.exact(Z.mask(n),x,fit))

def select(+w: Nat,+x: Nat,+y: Nat,+later: S.Value,fit: Z.Below(x,Z.weight(w)),
           ok: {later == S.word(S.sum(w,B.exclusive(w,x,y),B.low(w,Z.twice(B.masked(w,x,y))))) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ne(y,0n)),later,S.word(x)) == S.word(S.sum(w,x,y)) : S.Value}:
  match y:
    case 0n:
      %stopped(w,x,fit) : {S.word(x) == S.word(_) : S.Value}
      {==}
    case 1n+ +j:
      %round(w,x,1n+j) : {later == S.word(_) : S.Value}
      ok

def done(+w: Nat,+x: Nat,+raw: Nat,fit: Z.Below(x,Z.weight(w)),ok: T.Clear(w,raw)) ->
  {T.rounds(w,1n,x,B.low(w,raw)) == S.word(S.sum(w,x,B.low(w,raw))) : S.Value}:
  %Equal.sym(Nat,B.low(w,raw),0n,T.zero(w,raw,ok)) :
    {T.rounds(w,1n,x,_) == S.word(S.sum(w,x,_)) : S.Value}
  %stopped(w,x,fit) : {S.word(x) == S.word(_) : S.Value}
  {==}

def exclusive_fits(+n: Nat,+x: Nat,+y: Nat) -> Z.Below(B.exclusive(n,x,y),Z.weight(n)):
  %unroll(n,x,y) : Z.Below(_,Z.weight(n))
  fits(n,x,y)

# Each visit transfers the carry without changing the wrapped sum.
# After one visit per bit the remaining test must see zero.
def enough(+w: Nat,n: Nat,+k: Nat,+x: Nat,+raw: Nat,
           same: {Nat.add(n,k) == w : Nat},fit: Z.Below(x,Z.weight(w)),ok: T.Clear(k,raw)) ->
  {T.rounds(w,1n+n,x,B.low(w,raw)) == S.word(S.sum(w,x,B.low(w,raw))) : S.Value}:
  match n:
    case 0n:
      done(w,x,raw,fit,%same : T.Clear(_,raw)
        ok)
    case 1n+ +j:
      +y = B.low(w,raw)
      +next = Z.twice(B.masked(w,x,y))
      +a = B.exclusive(w,x,y)
      bits = T.masked(k,w,x,y,T.narrowed(k,w,raw,ok))
      ready = T.shifted(k,B.masked(w,x,y),bits)
      total = Equal.trans(Nat,Nat.add(j,1n+k),Nat.add(1n+j,k),w,T.moved(j,k),same)
      select(w,x,y,T.rounds(w,1n+j,a,B.low(w,next)),fit,enough(w,j,1n+k,a,next,total,exclusive_fits(w,x,y),ready))

def wrapped(+w: Nat,+x: Nat,+y: Nat) ->
  {T.rounds(w,1n+w,B.low(w,x),B.low(w,y)) ==
   S.word(S.sum(w,B.low(w,x),B.low(w,y))) : S.Value}:
  enough(w,w,0n,B.low(w,x),y,A.right_zero(w),B.low_fits(w,x),Unit{})
