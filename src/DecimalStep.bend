import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ByteCursor.bend as Cursor
import ./Complement.bend as C
import ./DecimalGuard.bend as D
import ./Division.bend as DV
import ./DivideBound.bend as DB
import ./Edges.bend as E
import ./Hash.bend as H
import ./Literal.bend as L
import ./Positive.bend as P
import ./Product.bend as M
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Threshold.bend as T
import ./Unsigned.bend as U

# One step of a decimal reader. The value stays below 2^k and the guard
# n > (2^k - 1 - d) / 10 holds exactly when n * 10 + d would leave that
# range. The width stays open in the lemmas, so 2^63 is never expanded.
def next(n: Nat, d: Nat) -> Nat:
  Nat.add(Nat.mul(n,10n),d)

def Clear(k: Nat, x: Nat) -> Data:
  {Z.high(k,x) == False{} : Bool}

def small(+k: Nat, +x: Nat, clear: Clear(k,x)) -> Z.Below(x,Z.weight(k)):
  P.below(k,x,
    %Equal.sym(Bool,Z.high(k,x),False{},clear) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})

def flag(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> Clear(k,x):
  Cursor.low(Z.high(k,x),
    %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) : {_ == True{} : Bool}
    R.smaller(x,Z.weight(k),fit))

# A subtraction below the largest value cannot borrow.
def reduced(w: Nat, x: Nat, d: Nat, fit: Z.Below(d,1n+x)) -> {S.difference(w,x,d) == Nat.sub(x,d) : Nat}:
  match x d:
    case 0n 0n:
      {==}
    case 1n+i 0n:
      {==}
    case 0n 1n+j:
      match j fit:
        case 0n _: match fit:
        case 1n+_ _: match fit:
    case 1n+i 1n+j:
      reduced(w,i,j,fit)

def not_above(c: Cmp) -> {Cmp.is_gt(c) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def negated(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def quotient(+k: Nat, +d: Nat) -> Nat:
  Nat.div(Nat.sub(Z.mask(k),d),10n)

def exceeds(+k: Nat, +n: Nat, +d: Nat, fit: Z.Below(d,Z.weight(k))) ->
  {Nat.is_gt(n,quotient(k,d)) == Z.high(k,next(n,d)) : Bool}:
  +m = Z.mask(k)
  +v = Nat.mul(n,10n)
  +room = Nat.sub(m,d)
  %Equal.sym(Bool,Nat.is_gt(n,quotient(k,d)),Bool.not(Nat.is_le(n,quotient(k,d))),not_above(Nat.cmp(n,quotient(k,d)))) :
    {_ == Z.high(k,next(n,d)) : Bool}
  %negated(Z.high(k,next(n,d))) : {Bool.not(Nat.is_le(n,quotient(k,d))) == _ : Bool}
  %Equal.sym(Bool,Bool.not(Z.high(k,next(n,d))),Nat.is_lt(next(n,d),Z.weight(k)),Z.within(k,next(n,d))) :
    {Bool.not(Nat.is_le(n,quotient(k,d))) == Bool.not(_) : Bool}
  %Equal.sym(Bool,Nat.is_lt(next(n,d),1n+m),Nat.is_le(next(n,d),m),Z.closed(next(n,d),m)) :
    {Bool.not(Nat.is_le(n,quotient(k,d))) == Bool.not(_) : Bool}
  %A.swap(d,v) : {Bool.not(Nat.is_le(n,quotient(k,d))) == Bool.not(Nat.is_le(_,m)) : Bool}
  %L.bound(9n,room,n,DV.magnitude(room,9n)) : {Bool.not(_) == Bool.not(Nat.is_le(Nat.add(d,v),m)) : Bool}
  %L.cancel(d,v,room) : {Bool.not(_) == Bool.not(Nat.is_le(Nat.add(d,v),m)) : Bool}
  %Equal.sym(Nat,Nat.add(d,room),m,O.restore(m,d,fit)) :
    {Bool.not(Nat.is_le(Nat.add(d,v),_)) == Bool.not(Nat.is_le(Nat.add(d,v),m)) : Bool}
  {==}

def top(k: Nat) -> {B.boundary(False{},k) == Z.mask(k) : Nat}:
  {==}

def allowed(+k: Nat, +x: Nat, +d: Nat, high: Clear(k,x), clear: Clear(k,d)) ->
  {S.safe(S.Minus{},k,x,d) == True{} : Bool}:
  match x d:
    case v 0n:
      {==}
    case 0n 1n+j:
      %Equal.sym(Bool,Z.high(k,0n),False{},high) :
        {Bool.or(Bool.not(Bool.or(_,Z.high(k,1n+j))),S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))) == True{} : Bool}
      %Equal.sym(Bool,Z.high(k,1n+j),False{},clear) :
        {Bool.or(Bool.not(_),S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))) == True{} : Bool}
      {==}
    case 1n+i 1n+j:
      %Equal.sym(Bool,Z.high(k,1n+i),False{},high) :
        {Bool.or(Bool.not(Bool.or(_,Z.high(k,1n+j))),S.test(S.Minus{},k,S.rank(k,1n+i),S.rank(k,1n+j))) == True{} : Bool}
      %Equal.sym(Bool,Z.high(k,1n+j),False{},clear) :
        {Bool.or(Bool.not(_),S.test(S.Minus{},k,S.rank(k,1n+i),S.rank(k,1n+j))) == True{} : Bool}
      {==}

def room_core(+k: Nat, +d: Nat, clear: Clear(k,d), fit: Z.Below(d,Z.weight(k))) ->
  {S.checked(S.safe(S.Minus{},k,Z.mask(k),d),S.difference(1n+k,Z.mask(k),d)) == S.word(Nat.sub(Z.mask(k),d)) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Minus{},k,Z.mask(k),d),True{},allowed(k,Z.mask(k),d,E.max_sign(k),clear)) :
    {S.checked(_,S.difference(1n+k,Z.mask(k),d)) == S.word(Nat.sub(Z.mask(k),d)) : S.Value}
  %Equal.sym(Nat,S.difference(1n+k,Z.mask(k),d),Nat.sub(Z.mask(k),d),reduced(1n+k,Z.mask(k),d,fit)) :
    {S.word(_) == S.word(Nat.sub(Z.mask(k),d)) : S.Value}
  {==}

def edge(+k: Nat, d: Nat) ->
  {S.checked(S.bound_safe(S.Minus{},k,False{},k,d),S.bound_result(S.Minus{},1n+k,False{},k,d)) ==
    S.checked(S.safe(S.Minus{},k,Z.mask(k),d),S.difference(1n+k,Z.mask(k),d)) : S.Value}:
  match d:
    case 0n: {==}
    case 1n+j: {==}

def bounded(+k: Nat, +d: Nat, clear: Clear(k,d) & Clear(k,d)) ->
  {S.checked(S.bound_safe(S.Minus{},k,False{},k,d),S.bound_result(S.Minus{},1n+k,False{},k,d)) ==
    S.word(Nat.sub(Z.mask(k),d)) : S.Value}:
  (a,b) = clear
  %Equal.sym(S.Value,S.checked(S.bound_safe(S.Minus{},k,False{},k,d),S.bound_result(S.Minus{},1n+k,False{},k,d)),
      S.checked(S.safe(S.Minus{},k,Z.mask(k),d),S.difference(1n+k,Z.mask(k),d)),edge(k,d)) :
    {_ == S.word(Nat.sub(Z.mask(k),d)) : S.Value}
  room_core(k,d,a,small(k,d,b))

def lowered(+x: Nat, +d: Nat) -> Z.Below(Nat.sub(x,d),1n+x):
  match x d:
    case v 0n:
      %Equal.sym(Nat,Nat.sub(v,0n),v,M.same(v)) : Z.Below(_,1n+v)
      R.self(v)
    case 0n 1n+j:
      Unit{}
    case 1n+ +i 1n+ +j:
      A.weaken(Nat.sub(i,j),1n+i,lowered(i,j))

def below_top(+k: Nat, +d: Nat) -> Z.Below(Nat.sub(Z.mask(k),d),1n+Z.mask(k)):
  lowered(Z.mask(k),d)

def smaller(+k: Nat, +x: Nat, fit: Z.Below(x,1n+Z.mask(k))) -> Z.Below(Nat.div(x,10n),1n+Z.mask(k)):
  T.grow(Nat.div(x,10n),1n+x,1n+Z.mask(k),DB.quotient(x,9n),fit)

# Keep the width a variable until every use of the largest value has
# disappeared. Instantiating it earlier would expand 2^63.
def limit(+k: Nat, +d: Nat) -> S.Value:
  S.checked(S.bound_safe(S.Minus{},k,False{},k,d),S.bound_result(S.Minus{},1n+k,False{},k,d))

def tenth(v: S.Value) -> S.Value:
  S.binary(S.SignedDiv{False{}},S.Exact{},v,S.word(10n))

def above(+n: Nat, v: S.Value) -> S.Value:
  S.binary(S.SignedGt{},S.Exact{},S.word(n),v)

def divided(+x: Nat, clear: Clear(63n,x)) -> {tenth(S.word(x)) == S.word(Nat.div(x,10n)) : S.Value}:
  D.quotient(S.negative_equal(63n,x),x,clear)

def compared(+n: Nat, +q: Nat, a: Clear(63n,n), b: Clear(63n,q)) ->
  {above(n,S.word(q)) == S.bit(Nat.is_gt(n,q)) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,n),False{},a) :
    {S.bit(Cmp.is_gt(Z.order(_,Z.high(63n,q),n,q))) == S.bit(Nat.is_gt(n,q)) : S.Value}
  %Equal.sym(Bool,Z.high(63n,q),False{},b) :
    {S.bit(Cmp.is_gt(Z.order(False{},_,n,q))) == S.bit(Nat.is_gt(n,q)) : S.Value}
  {==}

def under(+k: Nat, +x: Nat, fit: Z.Below(x,1n+Z.mask(k))) -> Clear(k,x):
  flag(k,x,fit)

def ranked(+k: Nat, +n: Nat, +d: Nat, +sixty: {k == 63n : Nat}, a: Clear(63n,n), b: Clear(k,d) & Clear(k,d) & Clear(k,d)) ->
  {above(n,tenth(limit(k,d))) == S.bit(Z.high(k,next(n,d))) : S.Value}:
  (p,r,t) = b
  +x = Nat.sub(Z.mask(k),d)
  +q = Nat.div(x,10n)
  %Equal.sym(S.Value,limit(k,d),S.word(x),bounded(k,d,(p,r))) :
    {above(n,tenth(_)) == S.bit(Z.high(k,next(n,d))) : S.Value}
  %Equal.sym(S.Value,tenth(S.word(x)),S.word(q),divided(x,
      %sixty : Clear(_,x)
      under(k,x,below_top(k,d)))) :
    {above(n,_) == S.bit(Z.high(k,next(n,d))) : S.Value}
  %Equal.sym(S.Value,above(n,S.word(q)),S.bit(Nat.is_gt(n,q)),compared(n,q,a,
      %sixty : Clear(_,q)
      under(k,q,smaller(k,x,below_top(k,d))))) :
    {_ == S.bit(Z.high(k,next(n,d))) : S.Value}
  %exceeds(k,n,d,small(k,d,t)) : {S.bit(Nat.is_gt(n,q)) == S.bit(_) : S.Value}
  {==}

# The source guard is exact: it rejects a digit if and only if the
# mathematical value n * 10 + d needs the sign bit.
def guard(+n: Nat, +d: Nat, a: Clear(63n,n), b: Clear(63n,d) & Clear(63n,d) & Clear(63n,d)) ->
  {above(n,tenth(limit(63n,d))) == S.bit(Z.high(63n,next(n,d))) : S.Value}:
  ranked(63n,n,d,{==},a,b)

# An accepted digit makes both wrapping operations exact.
def whole(+w: Nat, n: Nat, +m: Nat, fit: Z.Below(Nat.mul(n,m),Z.weight(w))) ->
  {S.multiply(w,n,m) == Nat.mul(n,m) : Nat}:
  match n m:
    case 0n _: {==}
    case 1n+ +i 0n: Equal.sym(Nat,Nat.mul(1n+i,0n),0n,H.times_zero(1n+i))
    case 1n+ +i 1n+ +j: R.exact(Z.mask(w),Nat.mul(1n+i,1n+j),fit)

def widened(+k: Nat, +n: Nat, clear: Clear(k,Nat.mul(n,10n))) ->
  {S.multiply(1n+k,n,10n) == Nat.mul(n,10n) : Nat}:
  whole(1n+k,n,10n,P.extend(k,Nat.mul(n,10n),small(k,Nat.mul(n,10n),clear)))

def fits(n: Nat, a: Clear(63n,n), b: Clear(63n,Nat.mul(n,10n))) -> {S.product_fits(n,10n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Bool,Z.high(63n,1n+i),False{},a) :
        {S.product_bound(Bool.xor(_,False{}),Nat.mul(S.absolute(_,1n+i),10n)) == True{} : Bool}
      %Equal.sym(Bool,Z.high(63n,Nat.mul(1n+i,10n)),False{},b) : {Bool.not(_) == True{} : Bool}
      {==}

def product(+n: Nat, a: Clear(63n,n), b: Clear(63n,Nat.mul(n,10n)) & Clear(63n,Nat.mul(n,10n))) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(n),S.word(10n)) == S.word(Nat.mul(n,10n)) : S.Value}:
  (p,q) = b
  +v = Nat.mul(n,10n)
  %Equal.sym(Bool,S.product_fits(n,10n),True{},fits(n,a,p)) :
    {S.checked(_,S.multiply(64n,n,10n)) == S.word(v) : S.Value}
  %Equal.sym(Nat,S.multiply(64n,n,10n),v,widened(63n,n,q)) :
    {S.word(_) == S.word(v) : S.Value}
  {==}

def total(+k: Nat, +n: Nat, +d: Nat, a: Clear(k,next(n,d)), b: Clear(k,next(n,d))) ->
  {S.checked(S.safe(S.Plus{},k,Nat.mul(n,10n),d),S.sum(1n+k,Nat.mul(n,10n),d)) == S.word(next(n,d)) : S.Value}:
  P.exact(k,Nat.mul(n,10n),d,(small(k,next(n,d),a),small(k,next(n,d),b)))

def prefix(+k: Nat, +n: Nat, +d: Nat, a: Clear(k,next(n,d))) -> Clear(k,Nat.mul(n,10n)):
  flag(k,Nat.mul(n,10n),A.first_addend(Nat.mul(n,10n),d,Z.weight(k),small(k,next(n,d),a)))

def accumulate(n: S.Value, d: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},n,S.word(10n)),d)

def updated(+n: Nat, +d: Nat, a: Clear(63n,n), +b: Clear(63n,next(n,d))) ->
  {accumulate(S.word(n),S.word(d)) == S.word(next(n,d)) : S.Value}:
  +v = S.word(Nat.mul(n,10n))
  %Equal.sym(S.Value,S.binary(S.SignedMul{False{}},S.Exact{},S.word(n),S.word(10n)),v,
      product(n,a,(prefix(63n,n,d,b),prefix(63n,n,d,b)))) :
    {S.calculate(S.Plus{},False{},S.Exact{},_,S.word(d)) == S.word(next(n,d)) : S.Value}
  total(63n,n,d,b,b)
