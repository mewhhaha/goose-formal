import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Arithmetic.bend as D
import ./Complement.bend as C
import ./Bounds.bend as A
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Threshold.bend as T

# The most negative k+1 bit integer has pattern 2^k. Its positive
# counterpart is one less. Their ranks are the two interval endpoints.
def same(n: Nat) -> {Nat.cmp(n,n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      same(i)

def minus_self(n: Nat) -> {Nat.sub(n,n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      minus_self(i)

def max_sign(+k: Nat) -> {Z.high(k,Z.mask(k)) == False{} : Bool}:
  +m = Z.mask(k)
  %Equal.sym(Bool,Z.high(k,m),Nat.is_ge(m,1n+m),Z.sign_threshold(k,m)) :
    {_ == False{} : Bool}
  %O.less(m,1n+m,R.self(m)) : {Nat.is_ge(m,1n+m) == Cmp.is_ge(_) : Bool}
  {==}

def min_sign(+k: Nat) -> {Z.high(k,Z.weight(k)) == True{} : Bool}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,h),Nat.is_ge(h,h),Z.sign_threshold(k,h)) :
    {_ == True{} : Bool}
  %same(h) : {Nat.is_ge(h,h) == Cmp.is_ge(_) : Bool}
  {==}

def maximum(+k: Nat) -> {S.rank(k,Z.mask(k)) == Z.mask(1n+k) : Nat}:
  +m = Z.mask(k)
  %Equal.sym(Bool,Z.high(k,m),False{},max_sign(k)) :
    {S.offset(_,1n+m,m) == Z.mask(1n+k) : Nat}
  %O.double(m) : {1n+Nat.add(m,m) == 1n+_ : Nat}
  {==}

def minimum(+k: Nat) -> {S.rank(k,Z.weight(k)) == 0n : Nat}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,h),True{},min_sign(k)) : {S.offset(_,h,h) == 0n : Nat}
  minus_self(h)

def min_fit(+k: Nat) -> Z.Below(Z.weight(k),Z.weight(1n+k)):
  +h = Z.weight(k)
  %O.halves(k) : Z.Below(h,_)
  R.below(h,Nat.add(h,h),
    %Equal.sym(Bool,Nat.is_lt(h,Nat.add(h,h)),True{},R.more(h,Z.mask(k))) : A.Truth(_)
    Unit{})

def max_fit(+k: Nat) -> Z.Below(Z.mask(k),Z.weight(1n+k)):
  B.lower(Z.mask(k),Z.weight(1n+k),min_fit(k))

def edge(low: Bool, k: Nat) -> Nat:
  match low:
    case True{}:
      Z.weight(k)
    case False{}:
      Z.mask(k)

def endpoint(low: Bool, k: Nat) -> Nat:
  match low:
    case True{}:
      0n
    case False{}:
      Z.mask(1n+k)

def fit(low: Bool, k: Nat) -> Z.Below(edge(low,k),Z.weight(1n+k)):
  match low:
    case True{}:
      min_fit(k)
    case False{}:
      max_fit(k)

def ordinal(low: Bool, k: Nat) -> {S.rank(k,edge(low,k)) == endpoint(low,k) : Nat}:
  match low:
    case True{}:
      minimum(k)
    case False{}:
      maximum(k)

def inverse(op: S.Math) -> S.Math:
  match op:
    case S.Plus{}:
      S.Minus{}
    case S.Minus{}:
      S.Plus{}

def left(op: S.Math, k: Nat, v: Nat) -> Nat:
  match op:
    case S.Plus{}:
      v
    case S.Minus{}:
      Z.weight(k)

def right(op: S.Math, k: Nat, v: Nat) -> Nat:
  left(inverse(op),k,v)

def direct(op: S.Math, k: Nat, u: Nat, v: Nat) ->
  {T.test(k,u,left(op,k,v),right(op,k,v)) == S.test(op,k,u,v) : Bool}:
  match op:
    case S.Plus{}:
      {==}
    case S.Minus{}:
      {==}

def opposite(op: S.Math, k: Nat, a: Nat, v: Nat) ->
  {T.test(k,a,right(op,k,v),left(op,k,v)) == S.test(inverse(op),k,a,v) : Bool}:
  match op:
    case S.Plus{}:
      {==}
    case S.Minus{}:
      {==}

def extract(op: S.Math, k: Nat, a: Nat, v: Nat, z: Nat,
            eq: M.Equation(inverse(op),k,a,v,z)) ->
  {Nat.add(left(op,k,v),z) == Nat.add(a,right(op,k,v)) : Nat}:
  match op:
    case S.Plus{}:
      eq
    case S.Minus{}:
      eq

def Direction(low: Bool, l: Nat, r: Nat) -> Type:
  match low:
    case True{}:
      Z.Below(l,1n+r)
    case False{}:
      Z.Below(r,1n+l)

def branch(low: Bool, c: Cmp) -> Bool:
  match low:
    case True{}:
      Cmp.is_ge(c)
    case False{}:
      Cmp.is_le(c)

def component(op: S.Math, k: Nat, v: Nat, p: Z.Below(v,Z.weight(1n+k))) ->
  Z.Below(left(op,k,v),Z.weight(1n+k)):
  match op:
    case S.Plus{}:
      p
    case S.Minus{}:
      min_fit(k)

def legal(low: Bool, +op: S.Math, +k: Nat, +v: Nat, fit_v: Z.Below(v,Z.weight(1n+k)),
          direction: Direction(low,left(op,k,v),right(op,k,v))) ->
  {T.test(k,endpoint(low,k),right(op,k,v),left(op,k,v)) == True{} : Bool}:
  match low:
    case True{}:
      T.lower_safe(k,left(op,k,v),right(op,k,v),component(inverse(op),k,v,fit_v),direction)
    case False{}:
      T.upper_safe(k,left(op,k,v),right(op,k,v),component(op,k,v,fit_v),direction)

# The threshold arithmetic itself must pass the checked interpreter.
def accepted(+low: Bool, +op: S.Math, +k: Nat, +y: Nat,
             valid: Z.Below(y,Z.weight(1n+k)),
             d: Direction(low,left(op,k,S.rank(k,y)),right(op,k,S.rank(k,y)))) ->
  {S.safe(inverse(op),k,edge(low,k),y) == True{} : Bool}:
  +a = edge(low,k)
  +v = S.rank(k,y)
  +w = endpoint(low,k)
  %M.correct(inverse(op),k,a,y,fit(low,k)) : {_ == True{} : Bool}
  %Equal.sym(Nat,S.rank(k,a),w,ordinal(low,k)) : {S.test(inverse(op),k,_,v) == True{} : Bool}
  %opposite(op,k,w,v) : {_ == True{} : Bool}
  legal(low,op,k,v,O.fits(k,y,valid),d)

def limit(low: Bool, op: S.Math, +k: Nat, y: Nat) -> Nat:
  S.result(inverse(op),1n+k,edge(low,k),y)

def equation(+low: Bool, +op: S.Math, +k: Nat, +y: Nat, valid: Z.Below(y,Z.weight(1n+k)),
             ok: {S.safe(inverse(op),k,edge(low,k),y) == True{} : Bool}) ->
  {Nat.add(left(op,k,S.rank(k,y)),S.rank(k,limit(low,op,k,y))) ==
   Nat.add(endpoint(low,k),right(op,k,S.rank(k,y))) : Nat}:
  +a = edge(low,k)
  +v = S.rank(k,y)
  +z = S.rank(k,limit(low,op,k,y))
  %ordinal(low,k) : {Nat.add(left(op,k,v),z) == Nat.add(_,right(op,k,v)) : Nat}
  extract(op,k,S.rank(k,a),v,z,M.sound(inverse(op),k,a,y,fit(low,k),valid,
    %Equal.sym(Bool,S.safe(inverse(op),k,a,y),True{},ok) : A.Truth(_)
    Unit{}))

def select(low: Bool, k: Nat, u: Nat, l: Nat, r: Nat, z: Nat, valid: Z.Below(u,Z.weight(1n+k)),
           d: Direction(low,l,r), eq: {Nat.add(l,z) == Nat.add(endpoint(low,k),r) : Nat}) ->
  {branch(low,Nat.cmp(u,z)) == T.test(k,u,l,r) : Bool}:
  match low:
    case True{}:
      T.lower(k,u,l,r,z,valid,d,eq)
    case False{}:
      T.upper(k,u,l,r,z,d,eq)

def duplication(low: Bool, +l: Nat, +r: Nat, d: Direction(low,l,r)) ->
  Direction(low,l,r) & Direction(low,l,r):
  match low:
    case True{}:
      C.twice(l,1n+r,d)
    case False{}:
      C.twice(r,1n+l,d)

def word(k: Nat, x: Nat) -> Nat:
  B.low(1n+k,x)

def rank(+k: Nat, x: Nat) -> Nat:
  S.rank(k,word(k,x))

def delta(+low: Bool, +op: S.Math, +k: Nat, y: Nat) -> Type:
  +v = rank(k,y)
  Direction(low,left(op,k,v),right(op,k,v))

def checked(low: Bool, k: Nat, x: Nat, ok: Bool, z: Nat) -> S.Value:
  match ok:
    case True{}:
      S.bit(branch(low,O.order(k,x,z)))
    case False{}:
      S.Fault{}

def comparison(+low: Bool, +op: S.Math, +k: Nat, x: Nat, +y: Nat) -> S.Value:
  +b = word(k,y)
  checked(low,k,word(k,x),S.safe(inverse(op),k,edge(low,k),b),limit(low,op,k,b))

def agrees(+low: Bool, +op: S.Math, +k: Nat, +x: Nat, +y: Nat,
           valid: delta(low,op,k,y) & delta(low,op,k,y)) ->
  {branch(low,O.order(k,word(k,x),limit(low,op,k,word(k,y)))) ==
   S.test(op,k,rank(k,x),rank(k,y)) : Bool}:
  (p,q) = valid
  +a = word(k,x)
  +b = word(k,y)
  +u = rank(k,x)
  +v = rank(k,y)
  +z = limit(low,op,k,b)
  +width : Nat = 1n+k
  %O.ordered(k,a,z,B.low_fits(width,x),D.fits(inverse(op),width,edge(low,k),b,fit(low,k))) :
    {branch(low,_) == S.test(op,k,u,v) : Bool}
  %direct(op,k,u,v) : {branch(low,Nat.cmp(u,S.rank(k,z))) == _ : Bool}
  select(low,k,u,left(op,k,v),right(op,k,v),S.rank(k,z),O.fits(k,a,B.low_fits(width,x)),p,
    equation(low,op,k,b,B.low_fits(width,y),accepted(low,op,k,b,B.low_fits(width,y),q)))

def success(+low: Bool, +op: S.Math, +k: Nat, +x: Nat, +y: Nat,
            valid: delta(low,op,k,y) & delta(low,op,k,y)) ->
  {comparison(low,op,k,x,y) == S.bit(S.test(op,k,rank(k,x),rank(k,y))) : S.Value}:
  (p,q) = valid
  +a = word(k,x)
  +b = word(k,y)
  +v = rank(k,y)
  +z = limit(low,op,k,b)
  +ok = S.safe(inverse(op),k,edge(low,k),b)
  %Equal.sym(Bool,ok,True{},accepted(low,op,k,b,B.low_fits(1n+k,y),p)) :
    {checked(low,k,a,_,z) == S.bit(S.test(op,k,rank(k,x),v)) : S.Value}
  %agrees(low,op,k,x,y,duplication(low,left(op,k,v),right(op,k,v),q)) :
    {S.bit(branch(low,O.order(k,a,z))) == S.bit(_) : S.Value}
  {==}

law threshold:
  for +low: Bool
  for +op: S.Math
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for direction: delta(low,op,k,y)
  {comparison(low,op,k,x,y) == S.bit(S.test(op,k,rank(k,x),rank(k,y))) : S.Value}

def threshold(low,op,k,x,y,direction):
  +v = rank(k,y)
  success(low,op,k,x,y,duplication(low,left(op,k,v),right(op,k,v),direction))
