import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Divide.bend as Q
import ./Edges.bend as E
import ./Literal.bend as L
import ./Threshold.bend as F
import ./Residue.bend as R
import ./SignedGroups.bend as J
import ./Sequence.bend as I
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Product.bend as P
import ./Grid.bend as G
import ./DivideBound.bend as T
import ./RootNumber.bend as N
import ./Unsigned.bend as U

# After the zero and sentinel guards the optimizer has four cases.
# Negative factors are compared directly with a negative quotient.
def exact(+k: Nat,+a: Bool,+b: Bool,x: Nat,y: Nat) -> Bool:
  P.range(k,Bool.xor(a,b),Nat.mul(S.absolute_at(k,a,x),S.absolute_at(k,b,y)))

def compare(+k: Nat,upper: Bool,s: Bool,x: Nat,+q: Nat) -> S.Value:
  match upper:
    case True{}: S.bit(Cmp.is_le(Z.order(s,Z.high(k,q),x,q)))
    case False{}: S.bit(Cmp.is_ge(Z.order(s,Z.high(k,q),x,q)))

def bound(+k: Nat,+low: Bool,+s: Bool,x: Nat) -> Nat:
  v = Nat.div(S.endpoint_magnitude(low,k),S.absolute_at(k,s,x))
  S.signed_bits(1n+k,Bool.xor(low,s),v)

def positive(s: Bool,+x: Nat) -> Bool:
  Cmp.is_gt(Z.order(s,False{},x,0n))

def test(+k: Nat,+a: Bool,+b: Bool,+x: Nat,+y: Nat) -> S.Value:
  S.choose(S.bit(positive(a,x)),
    S.choose(S.bit(positive(b,y)),
      compare(k,True{},a,x,bound(k,False{},b,y)),
      compare(k,False{},b,y,bound(k,True{},a,x))),
    S.choose(S.bit(positive(b,y)),
      compare(k,False{},a,x,bound(k,True{},b,y)),
      compare(k,False{},a,x,bound(k,False{},b,y))))

def both(+k: Nat,+x: Nat,+y: Nat,+m: Nat,valid: Z.Below(x,Z.weight(1n+k)),
         d: {Nat.sub(Z.weight(1n+k),y) == 1n+m : Nat}) ->
  {compare(k,False{},True{},x,bound(k,False{},True{},y)) == S.bit(exact(k,True{},True{},x,y)) : S.Value}:
  +w = Z.weight(1n+k)
  +a = Nat.sub(w,x)
  %Equal.sym(Nat,Nat.sub(w,y),1n+m,d) :
    {compare(k,False{},True{},x,S.signed_bits(1n+k,True{},Nat.div(Z.mask(k),_))) ==
     S.bit(P.range(k,False{},Nat.mul(a,_))) : S.Value}
  %T.lower(k,False{},x,m,valid) :
    {compare(k,False{},True{},x,S.signed_bits(1n+k,True{},Nat.div(Z.mask(k),1n+m))) == S.bit(_) : S.Value}
  {==}

def cases(+k: Nat,+a: Bool,+b: Bool,+x: Nat,+y: Nat,
          left: Z.Below(1n+x,Z.weight(1n+k)),right: Z.Below(1n+y,Z.weight(1n+k))) ->
  {test(k,a,b,1n+x,1n+y) == S.bit(exact(k,a,b,1n+x,1n+y)) : S.Value}:
  match a b:
    case False{} False{}:
      +q = Nat.div(Z.mask(k),1n+y)
      %Equal.sym(Nat,S.signed_bits(1n+k,False{},q),q,U.clear(k,q)) :
        {compare(k,True{},False{},1n+x,_) == S.bit(exact(k,False{},False{},1n+x,1n+y)) : S.Value}
      %T.upper(k,1n+x,y) : {compare(k,True{},False{},1n+x,q) == S.bit(_) : S.Value}
      {==}
    case False{} True{}:
      +v = Nat.sub(Z.weight(1n+k),1n+y)
      +q = bound(k,True{},False{},1n+x)
      %G.exchange(v,1n+x) :
        {compare(k,False{},True{},1n+y,q) == S.bit(P.range(k,True{},_)) : S.Value}
      %T.lower(k,True{},1n+y,x,right) :
        {compare(k,False{},True{},1n+y,q) == S.bit(_) : S.Value}
      {==}
    case True{} False{}:
      %T.lower(k,True{},1n+x,y,left) :
        {compare(k,False{},True{},1n+x,bound(k,True{},False{},1n+y)) == S.bit(_) : S.Value}
      {==}
    case True{} True{}:
      +w = Z.mask(1n+k)
      both(k,1n+x,1n+y,Nat.sub(w,1n+y),left,N.next(w,1n+y,right))

# Multiplication by -1 is exceptional just for MIN. For a negative
# input, |x| >= 2^k is equivalent to x <= 2^k in unsigned order.
def absolute_limit(+k: Nat,+x: Nat,valid: Z.Below(x,Z.weight(1n+k))) ->
  {Nat.is_ge(Nat.sub(Z.weight(1n+k),x),Z.weight(k)) == Nat.is_le(x,Z.weight(k)) : Bool}:
  +h = Z.weight(k)
  +w = Z.weight(1n+k)
  +u = Nat.sub(w,x)
  %Equal.sym(Bool,Nat.is_ge(u,h),Nat.is_le(h,u),F.reverse(u,h)) :
    {_ == Nat.is_le(x,h) : Bool}
  %L.cancel(x,h,u) : {_ == Nat.is_le(x,h) : Bool}
  %Equal.sym(Nat,Nat.add(x,u),w,O.restore(w,x,A.weaken(x,w,valid))) :
    {Nat.is_le(Nat.add(x,h),_) == Nat.is_le(x,h) : Bool}
  %O.halves(k) : {Nat.is_le(Nat.add(x,h),_) == Nat.is_le(x,h) : Bool}
  %A.swap(h,x) : {Nat.is_le(_,Nat.add(h,h)) == Nat.is_le(x,h) : Bool}
  L.cancel(h,x,h)

def at_end(+c: Cmp,p: A.Truth(Cmp.is_ge(c))) ->
  {Bool.not(Cmp.is_eq(c)) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: match p:
    case EQ{}: {==}
    case GT{}: {==}

def unit(+k: Nat,+s: Bool,+x: Nat,valid: Z.Below(x,Z.weight(1n+k)),
         side: O.Half(s,Z.weight(k),x)) ->
  {Bool.not(Nat.is_eq(x,Z.weight(k))) == P.range(k,Bool.xor(True{},s),S.absolute_at(k,s,x)) : Bool}:
  match s:
    case False{}:
      +h = Z.weight(k)
      %Equal.sym(Bool,P.range(k,True{},x),Nat.is_le(x,h),T.limit(k,True{},x)) :
        {Bool.not(Nat.is_eq(x,h)) == _ : Bool}
      %Equal.sym(Cmp,Nat.cmp(x,h),LT{},O.less(x,h,side)) :
        {Bool.not(Cmp.is_eq(_)) == Cmp.is_le(_) : Bool}
      {==}
    case True{}:
      +h = Z.weight(k)
      +u = Nat.sub(Z.weight(1n+k),x)
      %Equal.sym(Bool,Nat.is_ge(u,h),Nat.is_le(x,h),absolute_limit(k,x,valid)) :
        {Bool.not(Nat.is_eq(x,h)) == Bool.not(_) : Bool}
      at_end(Nat.cmp(x,h),
        %Equal.sym(Bool,Nat.is_ge(x,h),Nat.is_le(h,x),F.reverse(x,h)) : A.Truth(_)
        %Equal.sym(Bool,Nat.is_le(h,x),True{},F.le(h,x,side)) : A.Truth(_)
        Unit{})

def one(+k: Nat) -> {S.absolute_at(k,True{},Z.mask(1n+k)) == 1n : Nat}:
  +m = Z.mask(1n+k)
  %Equal.sym(Nat,Nat.sub(1n+m,m),1n+Nat.sub(m,m),N.next(m,m,R.self(m))) : {_ == 1n : Nat}
  %E.minus_self(m) : {1n+Nat.sub(m,m) == 1n+_ : Nat}
  {==}

def measure(+k: Nat,+x: Nat,+y: Nat) -> Bool:
  exact(k,Z.high(k,x),Z.high(k,y),x,y)

def minus_one(+k: Nat,+x: Nat,+y: Nat,p: {x == Z.mask(1n+k) : Nat},
              valid: Z.Below(y,Z.weight(1n+k))) ->
  {Bool.not(Nat.is_eq(y,Z.weight(k))) == measure(k,x,y) : Bool}:
  +m = Z.mask(1n+k)
  +s = Z.high(k,y)
  +v = S.absolute_at(k,s,y)
  %Equal.sym(Nat,x,m,p) : {Bool.not(Nat.is_eq(y,Z.weight(k))) == measure(k,_,y) : Bool}
  %Equal.sym(Bool,Z.high(k,m),True{},J.highest(k)) :
    {Bool.not(Nat.is_eq(y,Z.weight(k))) == exact(k,_,s,m,y) : Bool}
  %Equal.sym(Nat,S.absolute_at(k,True{},m),1n,one(k)) :
    {Bool.not(Nat.is_eq(y,Z.weight(k))) == P.range(k,Bool.xor(True{},s),Nat.mul(_,v)) : Bool}
  %Equal.sym(Nat,Nat.add(v,0n),v,A.right_zero(v)) :
    {Bool.not(Nat.is_eq(y,Z.weight(k))) == P.range(k,Bool.xor(True{},s),_) : Bool}
  unit(k,s,y,valid,O.sign(k,y))

def xor(+a: Bool,+b: Bool) -> {Bool.xor(a,b) == Bool.xor(b,a) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def swap(+k: Nat,+x: Nat,+y: Nat) -> {measure(k,x,y) == measure(k,y,x) : Bool}:
  +a = Z.high(k,x)
  +b = Z.high(k,y)
  +u = S.absolute_at(k,a,x)
  +v = S.absolute_at(k,b,y)
  %xor(a,b) : {measure(k,x,y) == P.range(k,_,Nat.mul(v,u)) : Bool}
  %G.exchange(u,v) : {measure(k,x,y) == P.range(k,Bool.xor(a,b),_) : Bool}
  {==}

def criterion(+k: Nat,+x: Nat,+y: Nat,minus: {Q.ones(1n+k,x) == True{} : Bool},
              valid: Z.Below(y,Z.weight(1n+k))) ->
  {Bool.not(Q.boundary(k,y)) == measure(k,x,y) : Bool}:
  match x y:
    case 0n 0n:
      minus_one(k,0n,0n,I.identical(0n,Z.mask(1n+k),
        %Equal.sym(Bool,Q.ones(1n+k,0n),True{},minus) : A.Truth(_) Unit{}),valid)
    case 0n 1n++j:
      minus_one(k,0n,1n+j,I.identical(0n,Z.mask(1n+k),
        %Equal.sym(Bool,Q.ones(1n+k,0n),True{},minus) : A.Truth(_) Unit{}),valid)
    case 1n++i 0n:
      minus_one(k,1n+i,0n,I.identical(1n+i,Z.mask(1n+k),
        %Equal.sym(Bool,Q.ones(1n+k,1n+i),True{},minus) : A.Truth(_) Unit{}),valid)
    case 1n++i 1n++j:
      minus_one(k,1n+i,1n+j,I.identical(1n+i,Z.mask(1n+k),
        %Equal.sym(Bool,Q.ones(1n+k,1n+i),True{},minus) : A.Truth(_) Unit{}),valid)

def compare_limit(op: S.Op,+low: Bool,x: Nat,+y: Nat,bad: Bool,zero: Bool) -> S.Value:
  allowed = Bool.not(Bool.or(zero,Bool.and(low,bad)))
  S.right(op,S.Exact{},x,S.checked(allowed,S.endpoint_quotient(63n,low,y)))

def paths(+x: Nat,+y: Nat,+a: Bool,+b: Bool,+zx: Bool,+zy: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(Bool.not(S.negative_equal(63n,y))),
    S.choose(S.bit(b),S.bit(Bool.not(S.negative_equal(63n,x))),
      S.choose(S.bit(Cmp.is_gt(Z.compare(x,0n))),
        S.choose(S.bit(Cmp.is_gt(Z.compare(y,0n))),
          compare_limit(S.SignedLe{},False{},x,y,b,zy),
          compare_limit(S.SignedGe{},True{},y,x,a,zx)),
        S.choose(S.bit(Cmp.is_gt(Z.compare(y,0n))),
          compare_limit(S.SignedGe{},True{},x,y,b,zy),
          compare_limit(S.SignedGe{},False{},x,y,b,zy)))))

def plain(+k: Nat,+x: Nat,+y: Nat) -> S.Value:
  +a = Z.high(k,x)
  +b = Z.high(k,y)
  S.choose(S.bit(positive(a,x)),
    S.choose(S.bit(positive(b,y)),
      compare(k,True{},a,x,S.endpoint_quotient(k,False{},y)),
      compare(k,False{},b,y,S.endpoint_quotient(k,True{},x))),
    S.choose(S.bit(positive(b,y)),
      compare(k,False{},a,x,S.endpoint_quotient(k,True{},y)),
      compare(k,False{},a,x,S.endpoint_quotient(k,False{},y))))

def without_zero(+k: Nat,+x: Nat,+y: Nat,valid: Z.Below(1n+x,Z.weight(1n+k)),
                 fit: Z.Below(1n+y,Z.weight(1n+k))) ->
  {plain(k,1n+x,1n+y) == S.bit(measure(k,1n+x,1n+y)) : S.Value}:
  cases(k,Z.high(k,1n+x),Z.high(k,1n+y),x,y,valid,fit)

def clean(+x: Nat,+y: Nat) ->
  {paths(x,y,False{},False{},False{},False{}) == plain(63n,x,y) : S.Value}:
  {==}

def special(+k: Nat,+x: Nat,+y: Nat,a: Bool,b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(Bool.not(Q.boundary(k,y))),
    S.choose(S.bit(b),S.bit(Bool.not(Q.boundary(k,x))),plain(k,x,y)))

def nonzero(+k: Nat,+x: Nat,+y: Nat,+a: Bool,+b: Bool,
            p: {Q.ones(1n+k,1n+x) == a : Bool},q: {Q.ones(1n+k,1n+y) == b : Bool},
            valid: Z.Below(1n+x,Z.weight(1n+k)),fit: Z.Below(1n+y,Z.weight(1n+k))) ->
  {special(k,1n+x,1n+y,a,b) == S.bit(measure(k,1n+x,1n+y)) : S.Value}:
  match a b:
    case True{} _:
      %criterion(k,1n+x,1n+y,p,fit) : {S.bit(Bool.not(Q.boundary(k,1n+y))) == S.bit(_) : S.Value}
      {==}
    case False{} True{}:
      %swap(k,1n+y,1n+x) : {S.bit(Bool.not(Q.boundary(k,1n+x))) == S.bit(_) : S.Value}
      %criterion(k,1n+y,1n+x,q,valid) : {S.bit(Bool.not(Q.boundary(k,1n+x))) == S.bit(_) : S.Value}
      {==}
    case False{} False{}: without_zero(k,x,y,valid,fit)

def shortcut(a: Bool,b: Bool,next: S.Value) -> S.Value:
  S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(True{}),next)

def decide(+k: Nat,+x: Nat,+y: Nat) -> S.Value:
  shortcut(Nat.is_eq(x,0n),Nat.is_eq(y,0n),special(k,x,y,Q.ones(1n+k,x),Q.ones(1n+k,y)))

def result(+k: Nat,+x: Nat,+y: Nat,valid: Z.Below(x,Z.weight(1n+k)),fit: Z.Below(y,Z.weight(1n+k))) ->
  {decide(k,x,y) == S.bit(measure(k,x,y)) : S.Value}:
  match x y:
    case 0n +j:
      %Equal.sym(Bool,Z.high(k,0n),False{},J.none(k)) :
        {S.bit(True{}) == S.bit(exact(k,_,Z.high(k,j),0n,j)) : S.Value}
      %P.zero(k,Bool.xor(False{},Z.high(k,j))) : {S.bit(True{}) == S.bit(_) : S.Value}
      {==}
    case 1n++i 0n:
      %swap(k,0n,1n+i) : {S.bit(True{}) == S.bit(_) : S.Value}
      %Equal.sym(Bool,Z.high(k,0n),False{},J.none(k)) :
        {S.bit(True{}) == S.bit(exact(k,_,Z.high(k,1n+i),0n,1n+i)) : S.Value}
      %P.zero(k,Bool.xor(False{},Z.high(k,1n+i))) : {S.bit(True{}) == S.bit(_) : S.Value}
      {==}
    case 1n++i 1n++j:
      nonzero(k,i,j,Q.ones(1n+k,1n+i),Q.ones(1n+k,1n+j),{==},{==},valid,fit)

def eliminate(+x: Nat,+y: Nat,+a: Bool,+b: Bool,+zx: Bool,+zy: Bool) ->
  {shortcut(zx,zy,paths(x,y,a,b,zx,zy)) == shortcut(zx,zy,special(63n,x,y,a,b)) : S.Value}:
  match a b zx zy:
    case _ _ True{} _: {==}
    case _ _ False{} True{}: {==}
    case True{} _ False{} False{}:
      %Q.minimum(63n,y,{==}) : {S.bit(Bool.not(S.negative_equal(63n,y))) == S.bit(Bool.not(_)) : S.Value}
      {==}
    case False{} True{} False{} False{}:
      %Q.minimum(63n,x,{==}) : {S.bit(Bool.not(S.negative_equal(63n,x))) == S.bit(Bool.not(_)) : S.Value}
      {==}
    case False{} False{} False{} False{}: clean(x,y)

def run(+x: Nat,+y: Nat) -> S.Value:
  +a = Nat.is_eq(x,0n)
  +b = Nat.is_eq(y,0n)
  shortcut(a,b,paths(x,y,S.negative_equal(0n,x),S.negative_equal(0n,y),a,b))

def reduced(+x: Nat,+y: Nat) -> {run(x,y) == decide(63n,x,y) : S.Value}:
  +a = Nat.is_eq(x,0n)
  +b = Nat.is_eq(y,0n)
  +left = S.negative_equal(0n,x)
  %Q.minus_one(64n,x,J.minus_one(x)) :
    {run(x,y) == shortcut(a,b,special(63n,x,y,_,Q.ones(64n,y))) : S.Value}
  %Q.minus_one(64n,y,J.minus_one(y)) :
    {run(x,y) == shortcut(a,b,special(63n,x,y,left,_)) : S.Value}
  eliminate(x,y,left,S.negative_equal(0n,y),a,b)

def words(+k: Nat,+x: Nat,+y: Nat) ->
  {decide(k,B.low(1n+k,x),B.low(1n+k,y)) == S.bit(measure(k,B.low(1n+k,x),B.low(1n+k,y))) : S.Value}:
  result(k,B.low(1n+k,x),B.low(1n+k,y),B.low_fits(1n+k,x),B.low_fits(1n+k,y))

law correct:
  for +x: Nat
  for +y: Nat
  {run(S.bits64(x),S.bits64(y)) == S.bit(S.product_fits(S.bits64(x),S.bits64(y))) : S.Value}

def correct(x,y):
  +x = x
  +y = y
  +a = S.bits64(x)
  +b = S.bits64(y)
  %Equal.sym(S.Value,run(a,b),decide(63n,a,b),reduced(a,b)) :
    {_ == S.bit(S.product_fits(a,b)) : S.Value}
  %Equal.sym(Bool,S.product_fits(a,b),P.exact(a,b),P.fits(a,b)) :
    {decide(63n,a,b) == S.bit(_) : S.Value}
  words(63n,x,y)
