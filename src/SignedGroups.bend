import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Finite.bend as N
import ./Groups.bend as F
import ./Leb.bend as D
import ./Mask.bend as M
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The compact literal -2^k consists of k zeros and a run of ones.
# Prove both its sign and the effect of comparing to this boundary.
def drop(n: Nat, +k: Nat, +x: Nat) ->
  {B.high(Nat.add(n,k),B.shift(n,x)) == B.high(k,x) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +tail = B.shift(i,x)
      %Equal.sym(Nat,B.half(Z.twice(tail)),tail,B.halve(tail)) :
        {B.high(Nat.add(i,k),_) == B.high(k,x) : Nat}
      drop(i,k,x)

def top(n: Nat) -> {B.high(n,Z.mask(1n+n)) == 1n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +a = Z.mask(1n+i)
      %Equal.sym(Nat,B.half(1n+Z.twice(a)),a,M.next(a)) : {B.high(i,_) == 1n : Nat}
      top(i)

def negative(+k: Nat, +n: Nat) ->
  {Z.high(Nat.add(k,n),B.shift(k,Z.mask(1n+n))) == True{} : Bool}:
  +m = Z.mask(1n+n)
  +a = B.shift(k,m)
  +b = Nat.add(k,n)
  %Equal.sym(Bool,Z.high(b,a),Nat.is_ne(B.high(b,a),0n),F.large(b,a)) :
    {_ == True{} : Bool}
  %Equal.sym(Nat,B.high(b,a),B.high(n,m),drop(k,n,m)) :
    {Nat.is_ne(_,0n) == True{} : Bool}
  %Equal.sym(Nat,B.high(n,m),1n,top(n)) :
    {Nat.is_ne(_,0n) == True{} : Bool}
  {==}

def scaled(k: Nat, +x: Nat, +y: Nat) ->
  {Nat.is_ge(x,B.shift(k,y)) == Nat.is_ge(B.high(k,x),y) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +b = B.shift(i,y)
      %Z.shift(x,b) : {_ == Nat.is_ge(B.high(1n+i,x),y) : Bool}
      %F.division(x) : {Nat.is_ge(_,b) == Nat.is_ge(B.high(1n+i,x),y) : Bool}
      scaled(i,B.half(x),y)

def offset(a: Nat, +x: Nat) -> {Nat.is_ge(a,Nat.add(a,x)) == Nat.is_eq(x,0n) : Bool}:
  match a x:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+i y:
      offset(i,y)

def equal(a: Nat, +x: Nat) -> {Nat.is_eq(a,Nat.add(a,x)) == Nat.is_eq(x,0n) : Bool}:
  match a x:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+i y:
      equal(i,y)

def sum(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  {Nat.add(C.word(n,True{},x),x) == Z.mask(n) : Nat}:
  %B.recover(n,x,fit) : {Nat.add(C.word(n,True{},x),_) == Z.mask(n) : Nat}
  C.negative(n,x)

def all(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  {Nat.is_eq(C.word(n,True{},x),Z.mask(n)) == Nat.is_eq(x,0n) : Bool}:
  +a = C.word(n,True{},x)
  %sum(n,x,fit) : {Nat.is_eq(a,_) == Nat.is_eq(x,0n) : Bool}
  equal(a,x)

def limit(+k: Nat, +n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(Nat.add(k,n)))) ->
  {Nat.is_ge(C.word(1n+Nat.add(k,n),True{},x),B.shift(k,Z.mask(1n+n))) ==
    Nat.is_eq(B.high(k,x),0n) : Bool}:
  +v = C.word(1n+Nat.add(k,n),True{},x)
  +q = B.high(k,x)
  +m = Z.mask(1n+n)
  %Equal.sym(Bool,Nat.is_ge(v,B.shift(k,m)),Nat.is_ge(B.high(k,v),m),scaled(k,v,m)) :
    {_ == Nat.is_eq(q,0n) : Bool}
  %A.right_succ(k,n) :
    {Nat.is_ge(B.high(k,C.word(_,True{},x)),m) == Nat.is_eq(q,0n) : Bool}
  %Equal.sym(Nat,B.high(k,C.word(Nat.add(k,1n+n),True{},x)),C.word(1n+n,True{},q),C.upper(k,1n+n,True{},x)) :
    {Nat.is_ge(_,m) == Nat.is_eq(q,0n) : Bool}
  %sum(1n+n,q,C.grow(n,q,D.quotient(k,n,x,fit))) :
    {Nat.is_ge(C.word(1n+n,True{},q),_) == Nat.is_eq(q,0n) : Bool}
  offset(C.word(1n+n,True{},q),q)

def and_true(+b: Bool) -> {Bool.and(b,True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def interval(+k: Nat, +top: Nat, +v: Nat, +lo: Nat) -> Bool:
  +s = Z.high(top,v)
  Bool.and(Cmp.is_ge(Z.order(s,Z.high(top,lo),v,lo)),Bool.or(s,Bool.not(Z.high(k,v))))

# -2^k <= x < 2^k if and only if no magnitude bit at k or above is set.
law range:
  for +k: Nat
  for +n: Nat
  for +s: Bool
  for +x: Nat
  for fit: Z.Below(x,Z.weight(Nat.add(k,n))) & Z.Below(x,Z.weight(Nat.add(k,n)))
  {interval(k,Nat.add(k,n),C.word(1n+Nat.add(k,n),s,x),B.shift(k,Z.mask(1n+n))) ==
    Nat.is_eq(B.high(k,x),0n) : Bool}

def range(k,n,s,x,fit):
  match s:
    case True{}:
      (p,q) = fit
      +t = Nat.add(k,n)
      +v = C.word(1n+t,True{},x)
      +lo = B.shift(k,Z.mask(1n+n))
      +goal = Nat.is_eq(B.high(k,x),0n)
      %Equal.sym(Bool,Z.high(t,lo),True{},negative(k,n)) :
        {Bool.and(Cmp.is_ge(Z.order(Z.high(t,v),_,v,lo)),Bool.or(Z.high(t,v),Bool.not(Z.high(k,v)))) == goal : Bool}
      %Equal.sym(Bool,Z.high(t,v),True{},C.sign(t,True{},x,p)) :
        {Bool.and(Cmp.is_ge(Z.order(_,True{},v,lo)),Bool.or(_,Bool.not(Z.high(k,v)))) == goal : Bool}
      %Equal.sym(Bool,Bool.and(Nat.is_ge(v,lo),True{}),Nat.is_ge(v,lo),and_true(Nat.is_ge(v,lo))) :
        {_ == goal : Bool}
      limit(k,n,x,q)
    case False{}:
      (p,q) = fit
      +t = Nat.add(k,n)
      +v = C.word(1n+t,False{},x)
      +lo = B.shift(k,Z.mask(1n+n))
      +goal = Nat.is_eq(B.high(k,x),0n)
      %Equal.sym(Bool,Z.high(t,lo),True{},negative(k,n)) :
        {Bool.and(Cmp.is_ge(Z.order(Z.high(t,v),_,v,lo)),Bool.or(Z.high(t,v),Bool.not(Z.high(k,v)))) == goal : Bool}
      %Equal.sym(Bool,Z.high(t,v),False{},C.sign(t,False{},x,p)) :
        {Bool.and(Cmp.is_ge(Z.order(_,True{},v,lo)),Bool.or(_,Bool.not(Z.high(k,v)))) == goal : Bool}
      %Equal.sym(Nat,v,B.low(1n+t,x),C.plain(1n+t,x)) :
        {Bool.not(Z.high(k,_)) == goal : Bool}
      %B.recover(1n+t,x,C.grow(t,x,q)) :
        {Bool.not(Z.high(k,B.low(1n+t,x))) == Nat.is_eq(B.high(k,_),0n) : Bool}
      F.below(k,B.low(1n+t,x))

def signed(+s: Bool, +v: Nat, +lo: Nat) ->
  {Bool.or(Bool.not(s),Nat.is_ge(v,lo)) == Cmp.is_ge(Z.order(s,True{},v,lo)) : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def sized(+k: Nat, +n: Nat, +v: Nat) ->
  {Z.high(1n+n,1n+B.high(k,v)) == Nat.is_ge(v,B.shift(k,Z.mask(1n+n))) : Bool}:
  %Equal.sym(Bool,Nat.is_ge(v,B.shift(k,Z.mask(1n+n))),Nat.is_ge(B.high(k,v),Z.mask(1n+n)),scaled(k,v,Z.mask(1n+n))) :
    {Z.high(1n+n,1n+B.high(k,v)) == _ : Bool}
  Z.sign_threshold(1n+n,1n+B.high(k,v))

def order(+k: Nat, +n: Nat, +v: Nat) ->
  {Bool.or(Bool.not(Z.high(Nat.add(k,n),v)),Z.high(1n+n,1n+B.high(k,v))) ==
   Cmp.is_ge(Z.order(Z.high(Nat.add(k,n),v),Z.high(Nat.add(k,n),B.shift(k,Z.mask(1n+n))),v,B.shift(k,Z.mask(1n+n)))) : Bool}:
  +lo = B.shift(k,Z.mask(1n+n))
  +s = Z.high(Nat.add(k,n),v)
  +a = Z.high(1n+n,1n+B.high(k,v))
  %Equal.sym(Bool,Z.high(Nat.add(k,n),lo),True{},negative(k,n)) :
    {Bool.or(Bool.not(s),a) == Cmp.is_ge(Z.order(s,_,v,lo)) : Bool}
  %Equal.sym(Bool,a,Nat.is_ge(v,lo),sized(k,n,v)) :
    {Bool.or(Bool.not(s),_) == Cmp.is_ge(Z.order(s,True{},v,lo)) : Bool}
  signed(s,v,lo)

law lower_bound:
  for +k: Nat
  for +n: Nat
  for +v: Nat
  for dim: {Nat.add(k,n) == 63n : Nat}
  for width: {Nat.sub(64n,k) == 1n+n : Nat}
  {S.lower_bound(k,v) == Cmp.is_ge(Z.compare(v,B.boundary(True{},k))) : Bool}

def lower_bound(k,n,v,dim,width):
  +v = v
  +k = k
  +n = n
  +lo = B.shift(k,Z.mask(Nat.sub(64n,k)))
  %dim :
    {Bool.or(Bool.not(Z.high(_,v)),Z.high(Nat.sub(64n,k),1n+B.high(k,v))) ==
      Cmp.is_ge(Z.order(Z.high(_,v),Z.high(_,lo),v,lo)) : Bool}
  +s = Z.high(Nat.add(k,n),v)
  %Equal.sym(Nat,Nat.sub(64n,k),1n+n,width) :
    {Bool.or(Bool.not(s),Z.high(_,1n+B.high(k,v))) ==
      Cmp.is_ge(Z.order(s,Z.high(Nat.add(k,n),B.shift(k,Z.mask(_))),v,B.shift(k,Z.mask(_)))) : Bool}
  order(k,n,v)

def test(+k: Nat, +v: Nat) -> Bool:
  Bool.and(S.lower_bound(k,v),Z.fits(k,v))

def exact(+k: Nat, +n: Nat, +s: Bool, +x: Nat, dims: {Nat.add(k,n) == 63n : Nat} & {Nat.add(k,n) == 63n : Nat},
          width: {Nat.sub(64n,k) == 1n+n : Nat},
          fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {interval(k,63n,C.word(64n,s,x),B.boundary(True{},k)) == Nat.is_eq(B.high(k,x),0n) : Bool}:
  (d1,d2) = dims
  +lo = B.shift(k,Z.mask(1n+n))
  +goal = Nat.is_eq(B.high(k,x),0n)
  %Equal.sym(Nat,Nat.sub(64n,k),1n+n,width) :
    {interval(k,63n,C.word(64n,s,x),B.shift(k,Z.mask(_))) == goal : Bool}
  %d1 :
    {interval(k,_,C.word(1n+_,s,x),lo) == goal : Bool}
  range(k,n,s,x,
    %Equal.sym(Nat,Nat.add(k,n),63n,d2) : Z.Below(x,Z.weight(_)) & Z.Below(x,Z.weight(_))
    fit)

def fixed(+k: Nat, +n: Nat, +s: Bool, +x: Nat, dim: {Nat.add(k,n) == 63n : Nat} & {Nat.add(k,n) == 63n : Nat},
          widths: {Nat.sub(64n,k) == 1n+n : Nat} & {Nat.sub(64n,k) == 1n+n : Nat},
          fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {test(k,C.word(64n,s,x)) == Nat.is_eq(B.high(k,x),0n) : Bool}:
  (p,q) = dim
  (a,b) = widths
  +v = C.word(64n,s,x)
  %Equal.sym(Bool,S.lower_bound(k,v),Cmp.is_ge(Z.compare(v,B.boundary(True{},k))),lower_bound(k,n,v,p,a)) :
    {Bool.and(_,Z.fits(k,v)) == Nat.is_eq(B.high(k,x),0n) : Bool}
  exact(k,n,s,x,R.duplicate(Nat,Nat.add(k,n),63n,q),b,fit)

def opposite(s: Bool, p: {s == Bool.not(s) : Bool}) -> Empty:
  match s:
    case True{}:
      %p : N.Passed(Some{_})
      Unit{}
    case False{}:
      %Equal.sym(Bool,False{},True{},p) : N.Passed(Some{_})
      Unit{}

def different(+n: Nat, +s: Bool, +x: Nat, +y: Nat, b: Bool, eq: {Nat.is_eq(x,y) == b : Bool},
              left: {Z.high(n,x) == s : Bool}, right: {Z.high(n,y) == Bool.not(s) : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      same = N.reflect(x,y,%Equal.sym(Bool,Nat.is_eq(x,y),True{},eq) : N.Passed(Some{_}) Unit{})
      Empty.absurd({True{} == False{} : Bool},opposite(s,
        %left : {_ == Bool.not(s) : Bool}
        %Equal.sym(Nat,x,y,same) : {Z.high(n,_) == Bool.not(s) : Bool}
        right))

def none(+n: Nat) -> {Z.high(n,0n) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(n,0n),Nat.is_ne(B.high(n,0n),0n),F.large(n,0n)) :
    {_ == False{} : Bool}
  %Equal.sym(Nat,B.high(n,0n),0n,F.dropped(n)) : {Nat.is_ne(_,0n) == False{} : Bool}
  {==}

def highest(+n: Nat) -> {Z.high(n,Z.mask(1n+n)) == True{} : Bool}:
  negative(0n,n)

def positive(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  {C.word(1n+n,False{},x) == x : Nat}:
  Equal.trans(Nat,C.word(1n+n,False{},x),B.low(1n+n,x),x,C.plain(1n+n,x),
    B.recover(1n+n,x,C.grow(n,x,fit)))

def selector(+n: Nat, +s: Bool, +x: Nat, +b: Bool) -> Bool:
  +v = C.word(1n+n,s,x)
  Bool.or(Bool.and(Nat.is_eq(v,0n),Bool.not(b)),Bool.and(Nat.is_eq(v,Z.mask(1n+n)),b))

def finish(+s: Bool, +ok: Bool, +b: Bool) ->
  {Bool.or(Bool.and(Bool.and(Bool.not(s),ok),Bool.not(C.flip(s,b))),Bool.and(Bool.and(s,ok),C.flip(s,b))) ==
   Bool.and(ok,Bool.not(b)) : Bool}:
  match s ok b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} _:
      {==}

# The sign bit of this group must match the copies in the quotient.
def accepted(+n: Nat, +s: Bool, +x: Nat, +b: Bool,
             fit: Z.Below(x,Z.weight(n)) & Z.Below(x,Z.weight(n))) ->
  {selector(n,s,x,C.flip(s,b)) == Bool.and(Nat.is_eq(x,0n),Bool.not(b)) : Bool}:
  match s:
    case True{}:
      (p,q) = fit
      +v = C.word(1n+n,True{},x)
      +t = C.flip(True{},b)
      +goal = Bool.and(Nat.is_eq(x,0n),Bool.not(b))
      %Equal.sym(Bool,Nat.is_eq(v,0n),False{},
        different(n,True{},v,0n,Nat.is_eq(v,0n),{==},C.sign(n,True{},x,p),none(n))) :
        {Bool.or(Bool.and(_,Bool.not(t)),Bool.and(Nat.is_eq(v,Z.mask(1n+n)),t)) == goal : Bool}
      %Equal.sym(Bool,Nat.is_eq(v,Z.mask(1n+n)),Nat.is_eq(x,0n),all(1n+n,x,C.grow(n,x,q))) :
        {Bool.or(False{},Bool.and(_,t)) == goal : Bool}
      finish(True{},Nat.is_eq(x,0n),b)
    case False{}:
      (p,q) = fit
      +v = C.word(1n+n,False{},x)
      +m = Z.mask(1n+n)
      +goal = Bool.and(Nat.is_eq(x,0n),Bool.not(b))
      %Equal.sym(Bool,Nat.is_eq(v,m),False{},
        different(n,False{},v,m,Nat.is_eq(v,m),{==},C.sign(n,False{},x,p),highest(n))) :
        {Bool.or(Bool.and(Nat.is_eq(v,0n),Bool.not(b)),Bool.and(_,b)) == goal : Bool}
      %Equal.sym(Nat,v,x,positive(n,x,q)) :
        {Bool.or(Bool.and(Nat.is_eq(_,0n),Bool.not(b)),False{}) == goal : Bool}
      finish(False{},Nat.is_eq(x,0n),b)

def zero_bit(+x: Nat) ->
  {Bool.and(Nat.is_eq(B.half(x),0n),Bool.not(B.odd(x))) == Nat.is_eq(x,0n) : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+y:
      {==}

def sign_bit(+s: Bool, +x: Nat) ->
  {B.test(6n,C.word(7n,s,x)) == C.flip(s,B.test(6n,x)) : Bool}:
  +q = B.high(6n,x)
  %Equal.sym(Nat,B.high(6n,C.word(7n,s,x)),C.word(1n,s,q),C.upper(6n,1n,s,x)) :
    {B.odd(_) == C.flip(s,B.odd(q)) : Bool}
  M.low_bit(C.flip(s,B.odd(q)),0n)

def last(+width: Nat, +v: Nat, +byte: Nat) -> Bool:
  +b = Nat.is_ne(B.masked(64n,byte,64n),0n)
  Bool.or(Bool.and(Nat.is_eq(v,0n),Bool.not(b)),Bool.and(Nat.is_eq(v,Z.mask(width)),b))

def decrease(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(7n+n))) ->
  Z.Below(B.high(7n,x),Z.weight(7n+n)):
  %A.swap(n,7n) : Z.Below(B.high(7n,x),Z.weight(_))
  A.filled(False{},n,7n,B.high(7n,x),D.quotient(7n,n,x,fit))

def done(+n: Nat, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(7n+n))) ->
  {last(8n+n,C.word(8n+n,s,B.high(7n,x)),C.word(7n,s,x)) == Nat.is_eq(B.high(6n,x),0n) : Bool}:
  +q = B.high(7n,x)
  +lo = C.word(7n,s,x)
  +goal = Nat.is_eq(B.high(6n,x),0n)
  %Equal.sym(Bool,Nat.is_ne(B.masked(64n,lo,64n),0n),B.test(6n,lo),B.masked_bit(6n,57n,lo)) :
    {selector(7n+n,s,q,_) == goal : Bool}
  %Equal.sym(Bool,B.test(6n,lo),C.flip(s,B.test(6n,x)),sign_bit(s,x)) :
    {selector(7n+n,s,q,_) == goal : Bool}
  %zero_bit(B.high(6n,x)) : {selector(7n+n,s,q,C.flip(s,B.test(6n,x))) == _ : Bool}
  accepted(7n+n,s,q,B.test(6n,x),C.twice(q,Z.weight(7n+n),
    decrease(n,x,fit)))

# Keep the size symbolic while instantiating the all-ones operand.
# Unfolding the unary numeral for 2^64 - 1 here would be impractical.
def compact(+k: Nat, +v: Nat) ->
  {Nat.is_eq(v,B.boundary(True{},k)) == Nat.is_eq(v,B.shift(k,Z.mask(Nat.sub(64n,k)))) : Bool}:
  {==}

def no_shift(+n: Nat, +v: Nat) ->
  {Nat.is_eq(v,B.shift(0n,Z.mask(n))) == Nat.is_eq(v,Z.mask(n)) : Bool}:
  {==}

def pattern(+v: Nat) -> {Nat.is_eq(v,B.boundary(True{},0n)) == Nat.is_eq(v,Z.mask(64n)) : Bool}:
  %Equal.sym(Bool,Nat.is_eq(v,B.boundary(True{},0n)),Nat.is_eq(v,B.shift(0n,Z.mask(Nat.sub(64n,0n)))),compact(0n,v)) :
    {_ == Nat.is_eq(v,Z.mask(64n)) : Bool}
  %Equal.sym(Nat,Nat.sub(64n,0n),64n,{==}) :
    {Nat.is_eq(v,B.shift(0n,Z.mask(_))) == Nat.is_eq(v,Z.mask(64n)) : Bool}
  no_shift(64n,v)

def adjacent(+x: Nat, +y: Nat) ->
  {Bool.and(Nat.is_ge(x,y),Nat.is_lt(x,1n+y)) == Nat.is_eq(x,y) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      {==}
    case 1n 0n:
      {==}
    case 2n+t 0n:
      {==}
    case 1n+j 1n+i:
      adjacent(j,i)

def maximum(+n: Nat, +x: Nat) ->
  {Bool.and(Z.high(n,1n+x),Bool.not(Z.high(n,x))) == Nat.is_eq(x,Z.mask(n)) : Bool}:
  +goal = Nat.is_eq(x,Z.mask(n))
  %Equal.sym(Bool,Z.high(n,1n+x),Nat.is_ge(1n+x,Z.weight(n)),Z.sign_threshold(n,1n+x)) :
    {Bool.and(_,Bool.not(Z.high(n,x))) == goal : Bool}
  %Equal.sym(Bool,Bool.not(Z.high(n,x)),Nat.is_lt(x,Z.weight(n)),Z.within(n,x)) :
    {Bool.and(Nat.is_ge(x,Z.mask(n)),_) == goal : Bool}
  adjacent(x,Z.mask(n))

def exact_one(+k: Nat, +width: Nat, +v: Nat,
              ok: {S.negative_equal(k,v) == Bool.and(Z.high(width,1n+v),Bool.not(Z.high(width,v))) : Bool}) ->
  {S.negative_equal(k,v) == Nat.is_eq(v,Z.mask(width)) : Bool}:
  Equal.trans(Bool,S.negative_equal(k,v),Bool.and(Z.high(width,1n+v),Bool.not(Z.high(width,v))),
    Nat.is_eq(v,Z.mask(width)),ok,maximum(width,v))

def minus_one(+v: Nat) ->
  {S.negative_equal(0n,v) == Nat.is_eq(v,Z.mask(64n)) : Bool}:
  exact_one(0n,64n,v,{==})

law boundary_equal:
  for +k: Nat
  for +v: Nat
  {S.negative_equal(k,v) == Nat.is_eq(v,B.boundary(True{},k)) : Bool}

def boundary_equal(k,v):
  match k:
    case 0n:
      Equal.trans(Bool,S.negative_equal(0n,v),Nat.is_eq(v,Z.mask(64n)),Nat.is_eq(v,B.boundary(True{},0n)),
        minus_one(v),Equal.sym(Bool,Nat.is_eq(v,B.boundary(True{},0n)),Nat.is_eq(v,Z.mask(64n)),pattern(v)))
    case 1n+i:
      match v:
        case 0n: {==}
        case 1n+j: {==}

# Comparing a returned sentinel against zero only needs its top bit.
# At width n+1 a shift by k pushes that bit out exactly when k >= n+1.
def shift_empty(k: Nat) -> {B.shift(k,0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      %Equal.sym(Nat,B.shift(i,0n),0n,shift_empty(i)) : {Z.twice(_) == 0n : Nat}
      {==}

def never_below_zero(i: Nat) -> {False{} == Nat.is_lt(i,0n) : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      {==}

def retained(+n: Nat, +k: Nat) ->
  {Nat.is_ne(B.high(n,B.shift(k,Z.mask(Nat.sub(1n+n,k)))),0n) == Nat.is_lt(k,1n+n) : Bool}:
  match n k:
    case +m 0n:
      %Equal.sym(Nat,B.high(m,Z.mask(1n+m)),1n,top(m)) : {Nat.is_ne(_,0n) == True{} : Bool}
      {==}
    case 0n 1n+ +i:
      %Equal.sym(Nat,B.shift(1n+i,0n),0n,shift_empty(1n+i)) : {Nat.is_ne(_,0n) == Nat.is_lt(i,0n) : Bool}
      never_below_zero(i)
    case 1n+ +m 1n+ +i:
      +tail = B.shift(i,Z.mask(Nat.sub(1n+m,i)))
      %Equal.sym(Nat,B.half(Z.twice(tail)),tail,B.halve(tail)) :
        {Nat.is_ne(B.high(m,_),0n) == Nat.is_lt(i,1n+m) : Bool}
      retained(m,i)

law sentinel_sign:
  for +k: Nat
  {Z.high(63n,B.boundary(True{},k)) == Nat.is_lt(k,64n) : Bool}

def sentinel_sign(k):
  +k = k
  +v = B.boundary(True{},k)
  %Equal.sym(Bool,Z.high(63n,v),Nat.is_ne(B.high(63n,v),0n),F.large(63n,v)) :
    {_ == Nat.is_lt(k,64n) : Bool}
  retained(63n,k)

def sign_test(+s: Bool, +v: Nat) ->
  {Cmp.is_lt(Z.order(s,False{},v,0n)) == s : Bool}:
  match s v:
    case True{} _:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+n:
      {==}

law sentinel_test:
  for +k: Nat
  {S.against_zero(S.word(0n),S.SignedLt{},k) ==
   S.bit(Cmp.is_lt(Z.compare(B.boundary(True{},k),0n))) : S.Value}

def sentinel_test(k):
  +k = k
  +v = B.boundary(True{},k)
  %sentinel_sign(k) : {S.bit(_) == S.bit(Cmp.is_lt(Z.compare(v,0n))) : S.Value}
  %sign_test(Z.high(63n,v),v) : {S.bit(_) == S.bit(Cmp.is_lt(Z.compare(v,0n))) : S.Value}
  {==}
