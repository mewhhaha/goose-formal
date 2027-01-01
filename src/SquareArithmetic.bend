import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./DecimalCapacity.bend as K
import ./Residue.bend as R
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./IntervalTotal.bend as I
import ./ProbeExact.bend as X
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# Keep the exponent abstract while using bounds on products and sums.
def AtMost(+w: Nat,+x: Nat) -> Data:
  {Nat.is_lt(x,1n+Z.weight(w)) == True{} : Bool}

def Top(+x: Nat) -> Data: AtMost(11n,x)

def low(+w: Nat,+x: Nat,p: AtMost(w,x)) -> G.Le(x,Z.weight(w)):
  I.strict(x,1n+Z.weight(w),p)

def grows(+w: Nat,+b: Nat,+x: Nat,p: AtMost(w,x),q: Z.Below(w,b)) ->
  Z.Below(x,Z.weight(b)):
  F.strict(x,Z.weight(w),Z.weight(b),low(w,x,p),T.small(w,b,q))

def total(+w: Nat,+x: Nat,+y: Nat,p: AtMost(w,x),q: AtMost(w,y)) ->
  AtMost(1n+w,Nat.add(x,y)):
  I.inside(Nat.add(x,y),1n+Z.weight(1n+w),
    %I.doubled(w) : G.Le(Nat.add(x,y),_)
    G.total(x,y,Z.weight(w),Z.weight(w),low(w,x,p),low(w,y,q)))

def square(+x: Nat) -> Nat: Nat.mul(x,x)

def squared(+x: Nat,+y: Nat,+p: {Nat.is_lt(x,1n+y) == True{} : Bool}) -> G.Le(square(x),square(y)):
  G.chain(square(x),Nat.mul(x,y),square(y),
    %G.exchange(y,x) : G.Le(square(x),_)
    G.times(x,y,x,I.strict(x,1n+y,p)),G.times(x,y,y,I.strict(x,1n+y,p)))

def bounded(+w: Nat,+x: Nat,p: AtMost(w,x)) -> AtMost(Nat.add(w,w),square(x)):
  I.inside(square(x),1n+Z.weight(Nat.add(w,w)),
    %Equal.sym(Nat,Z.weight(Nat.add(w,w)),square(Z.weight(w)),K.times2(w,w)) : G.Le(square(x),_)
    squared(x,Z.weight(w),p))

def Clear(+x: Nat) -> Data: {Z.high(63n,x) == False{} : Bool}

def clear(+x: Nat,p: Top(x)) -> Clear(x):
  T.sign(63n,x,grows(11n,63n,x,p,I.strict(11n,63n,{==})))

def accepts(+x: Nat,p: Clear(x),q: Clear(square(x))) -> {S.product_fits(x,x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Bool,Z.high(63n,1n+j),False{},p) :
        {S.product_bound(Bool.xor(_,_),Nat.mul(S.absolute(_,1n+j),S.absolute(_,1n+j))) == True{} : Bool}
      %Equal.sym(Bool,Z.high(63n,square(1n+j)),False{},q) : {Bool.not(_) == True{} : Bool}
      {==}

def whole(+w: Nat,x: Nat,p: Z.Below(square(x),Z.weight(w))) ->
  {S.multiply(w,x,x) == square(x) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +j: R.exact(Z.mask(w),square(1n+j),p)

def exact_product(+x: Nat,p: Clear(x),+q: AtMost(Nat.add(11n,11n),square(x))) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(x),S.word(x)) == S.word(square(x)) : S.Value}:
  %Equal.sym(Bool,S.product_fits(x,x),True{},accepts(x,p,T.sign(63n,square(x),
      grows(Nat.add(11n,11n),63n,square(x),q,I.strict(Nat.add(11n,11n),63n,{==}))))) :
    {S.checked(_,S.multiply(64n,x,x)) == S.word(square(x)) : S.Value}
  %Equal.sym(Nat,S.multiply(64n,x,x),square(x),whole(64n,x,
      grows(Nat.add(11n,11n),64n,square(x),q,I.strict(Nat.add(11n,11n),64n,{==})))) :
    {S.word(_) == S.word(square(x)) : S.Value}
  {==}

def product(+x: Nat,+p: Top(x)) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(x),S.word(x)) == S.word(square(x)) : S.Value}:
  exact_product(x,clear(x,p),bounded(11n,x,p))

def add(x: S.Value,y: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},x,S.word(y))

def added(+w: Nat,+x: Nat,+y: Nat,+p: AtMost(w,Nat.add(x,y)),+q: {Nat.is_lt(w,62n) == True{} : Bool}) ->
  {add(S.word(x),y) == S.word(Nat.add(x,y)) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Plus{},63n,x,y),True{},I.roomy(62n,x,y,grows(w,62n,Nat.add(x,y),p,I.strict(w,62n,q)))) :
    {S.checked(_,S.sum(64n,x,y)) == S.word(Nat.add(x,y)) : S.Value}
  %Equal.sym(Nat,S.sum(64n,x,y),Nat.add(x,y),I.added(62n,x,y,grows(w,62n,Nat.add(x,y),p,I.strict(w,62n,q)))) :
    {S.word(_) == S.word(Nat.add(x,y)) : S.Value}
  {==}

def shifted(v: S.Value) -> S.Value: S.apply(~S.shr_signed,v,S.word(1n))

def right(+x: Nat,p: Clear(x)) ->
  {shifted(S.word(x)) == S.word(B.half(x)) : S.Value}:
  %Equal.sym(Nat,S.signed_shift(x,1n),B.half(x),I.half(x,p)) :
    {S.word(_) == S.word(B.half(x)) : S.Value}
  {==}

def plus_one(+x: Nat,+p: AtMost(12n,x)) ->
  {shifted(add(S.word(x),1n)) == S.word(B.half(Nat.add(x,1n))) : S.Value}:
  +y = Nat.add(x,1n)
  +one = I.inside(1n,1n+Z.weight(12n),A.weaken(1n,Z.weight(12n),T.small(0n,12n,I.strict(0n,12n,{==}))))
  +fit = total(12n,x,1n,p,one)
  %Equal.sym(S.Value,add(S.word(x),1n),S.word(y),added(13n,x,1n,fit,{==})) :
    {shifted(_) == S.word(B.half(y)) : S.Value}
  right(y,T.sign(63n,y,grows(13n,63n,y,fit,I.strict(13n,63n,{==}))))

def midpoint(lo: Nat, hi: Nat) -> S.Value:
  shifted(add(add(S.word(lo),hi),1n))

def middle(+lo: Nat,+hi: Nat,p: Top(lo),q: Top(hi)) ->
  {midpoint(lo,hi) == S.word(B.half(Nat.add(Nat.add(lo,hi),1n))) : S.Value}:
  +fit = total(11n,lo,hi,p,q)
  %Equal.sym(S.Value,add(S.word(lo),hi),S.word(Nat.add(lo,hi)),added(12n,lo,hi,fit,{==})) :
    {shifted(add(_,1n)) == S.word(B.half(Nat.add(Nat.add(lo,hi),1n))) : S.Value}
  plus_one(Nat.add(lo,hi),fit)

def shrink(+w: Nat,+x: Nat,+j: Nat,+eq: {x == 1n+j : Nat},p: {Z.high(2n+w,x) == False{} : Bool}) ->
  {S.calculate_at(2n+w,S.Minus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(j) : S.Value}:
  %Equal.sym(Nat,x,1n+j,eq) :
    {S.calculate_at(2n+w,S.Minus{},False{},S.Exact{},S.word(_),S.word(1n)) == S.word(j) : S.Value}
  X.previous(w,j,S.Exact{},%eq : {Z.high(2n+w,_) == False{} : Bool} p)

def previous(+x: Nat,+j: Nat,eq: {x == 1n+j : Nat},p: Top(x)) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(j) : S.Value}:
  shrink(61n,x,j,eq,clear(x,p))
