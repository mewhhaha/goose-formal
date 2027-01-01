import Base
import ./BINDINGS.bend as Site
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./Model.bend as M
import ./ProbeStep.bend as P
import ./ProbeTable.bend as F
import ./RehashBounds.bend as Q
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as T

def Fit(c: Nat) -> Data:
  {Z.high(30n,1n+c) == False{} : Bool}

def need(c: Nat) -> Nat:
  Z.twice(1n+c)

def Sized(+base: Nat, +c: Nat, +v: S.Value) -> Type:
  &k:Nat -> {v == S.word(Z.weight(k)) : S.Value} & Q.Small(Z.weight(k)) &
    W.Less(base,1n+Z.weight(k)) & W.Less(Z.twice(1n+c),Z.weight(k))

def loop(n: Nat, +r: S.Value, x: Nat) -> S.Value:
  M.loop0_0(n,r,r,S.word(x))

def more(n: Nat, +r: S.Value, x: Nat) -> S.Value:
  S.bind(S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)), +s => M.loop0_0(n,r,r,s))

def twice(x: S.Value) -> S.Value:
  S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),x)

def product(+n: Nat, +few: {Z.high(30n,n) == False{} : Bool}) ->
  {twice(S.word(n)) == S.word(Z.twice(n)) : S.Value}:
  T.product(n,E.above(33n,30n,n,few),E.above(32n,31n,Z.twice(n),T.doubled(30n,n,few)))

def increment(+c: Nat, +few: Fit(c)) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(c),S.word(1n)) == S.word(1n+c) : S.Value}:
  P.plus_one(63n,c,E.below(63n,1n+c,E.above(33n,30n,1n+c,few)))

def exact(+r: S.Value, +c: Nat, raw: {S.member(r,Site.count()) == S.word(c) : S.Value}, +few: Fit(c)) ->
  {twice(S.calculate(S.Plus{},False{},S.Exact{},S.member(r,Site.count()),S.word(1n))) == S.word(Z.twice(1n+c)) : S.Value}:
  %Equal.sym(S.Value,S.member(r,Site.count()),S.word(c),raw) :
    {twice(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n))) == S.word(Z.twice(1n+c)) : S.Value}
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(c),S.word(1n)),S.word(1n+c),increment(c,few)) :
    {twice(_) == S.word(Z.twice(1n+c)) : S.Value}
  product(1n+c,few)

def turn(+n: Nat, +r: S.Value, +x: Nat, +c: Nat, raw: {S.member(r,Site.count()) == S.word(c) : S.Value},
         +fits: Q.Small(x), +few: Fit(c)) ->
  {loop(1n+n,r,x) == S.choose(S.bit(Nat.is_le(x,Z.twice(1n+c))),more(n,r,x),S.word(x)) : S.Value}:
  +t = Z.twice(1n+c)
  +end = S.choose(S.bit(Nat.is_le(x,t)),more(n,r,x),S.word(x))
  %Equal.sym(S.Value,twice(S.calculate(S.Plus{},False{},S.Exact{},S.member(r,Site.count()),S.word(1n))),S.word(t),
    exact(r,c,raw,few)) :
    {S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(x),_),more(n,r,x),S.word(x)) == end : S.Value}
  %Equal.sym(Cmp,Z.compare(x,t),Nat.cmp(x,t),T.unsigned(x,t,E.above(31n,32n,x,fits),
    E.above(32n,31n,t,T.doubled(30n,1n+c,few)))) :
    {S.choose(S.bit(Cmp.is_le(_)),more(n,r,x),S.word(x)) == end : S.Value}
  {==}

def more_than(+a: Nat, +b: Nat, yes: W.Less(b,a)) -> {Nat.is_le(a,b) == False{} : Bool}:
  %Equal.sym(Bool,Nat.is_le(a,b),Bool.not(Nat.is_lt(b,a)),E.reversed(a,b)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(b,a),True{},yes) : {Bool.not(_) == False{} : Bool}
  {==}

def past(+a: Nat, +b: Nat, cmp: Bool, no: {Nat.is_le(a,b) == False{} : Bool},
         same: {Nat.is_lt(b,a) == cmp : Bool}) -> W.Less(b,a):
  match cmp:
    case True{}: same
    case False{}:
      L.conflict(W.Less(b,a),%no : {_ == True{} : Bool}
        %Equal.sym(Bool,Nat.is_le(a,b),Bool.not(Nat.is_lt(b,a)),E.reversed(a,b)) : {_ == True{} : Bool}
        %Equal.sym(Bool,Nat.is_lt(b,a),False{},same) : {Bool.not(_) == True{} : Bool} {==})

def shift(+x: Nat, +c: Nat, legal: {Nat.is_le(x,Z.twice(1n+c)) == True{} : Bool}, +few: Fit(c)) ->
  Q.Small(Z.twice(x)):
  +t = Z.twice(1n+c)
  bound : Z.Below(t,Z.weight(31n)) = E.below(31n,t,T.doubled(30n,1n+c,few))
  T.doubled(31n,x,F.sign(31n,x,A.le_below(x,t,Z.weight(31n),L.truth(Nat.is_le(x,t),legal),bound)))

def stop(+w: Nat, +c: Nat, enough: {Nat.is_lt(Nat.add(Z.weight(w),0n),2n+c) == False{} : Bool}) ->
  W.Less(Z.twice(1n+c),Z.weight(1n+w)):
  +h = Z.weight(w)
  %Equal.sym(Bool,Nat.is_lt(Z.twice(1n+c),Z.twice(h)),Nat.is_lt(1n+c,h),T.scaled(1n+c,h)) :
    {_ == True{} : Bool}
  E.beyond(2n+c,h,%A.right_zero(h) : {Nat.is_lt(_,2n+c) == False{} : Bool} enough)

def choose(+base: Nat, +c: Nat, +k: Nat, +v: S.Value, test: Bool,
           same: {Nat.is_le(Z.weight(k),Z.twice(1n+c)) == test : Bool}, clear: Q.Small(Z.weight(k)),
           initial: W.Less(base,1n+Z.weight(k)), next: {Nat.is_le(Z.weight(k),Z.twice(1n+c)) == True{} : Bool} -> Sized(base,c,v)) ->
  Sized(base,c,S.choose(S.bit(test),v,S.word(Z.weight(k)))):
  match test:
    case True{}: next(same)
    case False{}: (k,{==},clear,initial,past(Z.weight(k),Z.twice(1n+c),Nat.is_lt(Z.twice(1n+c),Z.weight(k)),same,{==}))

def later(+n: Nat, +r: S.Value, +x: Nat, +c: Nat, +base: Nat, width: Q.Small(Z.twice(x)),
          step: Sized(base,c,loop(n,r,Z.twice(x)))) ->
  Sized(base,c,more(n,r,x)):
  %Equal.sym(S.Value,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)),S.word(Z.twice(x)),
    T.shifted(x,E.above(32n,32n,Z.twice(x),width))) : Sized(base,c,S.bind(_, +v => M.loop0_0(n,r,r,v)))
  step

# There are length+1 visits, including the final failed comparison.
# Each doubling increases the half-size by at least one.
def sized(n: Nat, +r: S.Value, +w: Nat, +c: Nat, +base: Nat, +raw: {S.member(r,Site.count()) == S.word(c) : S.Value},
          +few: Fit(c), +clear: Q.Small(Z.weight(1n+w)), +initial: W.Less(base,1n+Z.weight(1n+w)),
          enough: {Nat.is_lt(Nat.add(Z.weight(w),n),2n+c) == False{} : Bool}) ->
  Sized(base,c,loop(1n+n,r,Z.weight(1n+w))):
  match n:
    case 0n:
      +x = Z.weight(1n+w)
      +yes = stop(w,c,enough)
      %Equal.sym(S.Value,loop(1n,r,x),S.choose(S.bit(Nat.is_le(x,Z.twice(1n+c))),more(0n,r,x),S.word(x)),
        turn(0n,r,x,c,raw,clear,few)) : Sized(base,c,_)
      %Equal.sym(Bool,Nat.is_le(x,Z.twice(1n+c)),False{},more_than(x,Z.twice(1n+c),yes)) :
        Sized(base,c,S.choose(S.bit(_),more(0n,r,x),S.word(x)))
      (1n+w,{==},clear,initial,yes)
    case 1n+ +j:
      +x = Z.weight(1n+w)
      %Equal.sym(S.Value,loop(2n+j,r,x),S.choose(S.bit(Nat.is_le(x,Z.twice(1n+c))),more(1n+j,r,x),S.word(x)),
        turn(1n+j,r,x,c,raw,clear,few)) : Sized(base,c,_)
      choose(base,c,1n+w,more(1n+j,r,x),Nat.is_le(x,Z.twice(1n+c)),{==},clear,initial,legal =>
        +width = shift(x,c,legal,few)
        +larger = N.smaller(x,Z.weight(2n+w),F.positive(1n+w))
        later(1n+j,r,x,c,base,width,
          sized(j,r,1n+w,c,base,raw,few,width,R.less(base,1n+x,1n+Z.weight(2n+w),initial,larger),
            T.visit(Z.mask(w),j,2n+c,enough))))

def begin(+r: S.Value, +n: Nat, +c: Nat, +raw: {S.member(r,Site.count()) == S.word(c) : S.Value},
          few: Fit(c), enough: {Nat.is_le(c,n) == True{} : Bool}) ->
  Sized(Site.base(),c,loop(1n+n,r,Site.base())):
  +ok : {Nat.is_lt(n,c) == False{} : Bool} = R.negated(Nat.is_lt(n,c),
    %E.reversed(c,n) : {_ == True{} : Bool} enough)
  sized(n,r,Site.width(),c,Site.base(),raw,few,{==},{==},T.beyond(Site.spare(),2n+n,2n+c,ok))

def powers(a: Nat, b: Nat, smaller: W.Less(Z.weight(a),Z.weight(b))) -> W.Less(a,b):
  match a b:
    case +x 0n: L.conflict(W.Less(x,0n),R.nothing(Z.mask(x),smaller))
    case 0n 1n+y: {==}
    case 1n+ +x 1n+ +y:
      powers(x,y,%T.scaled(Z.weight(x),Z.weight(y)) : {_ == True{} : Bool} smaller)

def below(+k: Nat, +w: Nat, small: {Z.high(w,Z.weight(k)) == False{} : Bool}) -> W.Less(k,w):
  powers(k,w,N.smaller(Z.weight(k),Z.weight(w),E.below(w,Z.weight(k),small)))

def exponent(+k: Nat, small: Q.Small(Z.weight(k))) -> W.Less(k,63n):
  R.less(k,32n,63n,below(k,32n,small),{==})

def cover(+n: Nat, +base: Nat, +t: Nat, +size: Nat, first: Bool, eq: {Nat.is_le(n,base) == first : Bool},
          guard: {Bool.or(first,Nat.is_le(n,t)) == True{} : Bool}, a: W.Less(base,1n+size), b: W.Less(t,size)) ->
  W.Less(n,1n+size):
  match first:
    case True{}: V.through(n,1n+base,1n+size,Q.enter(n,base,eq),a)
    case False{}: R.less(n,1n+t,1n+size,Q.enter(n,t,guard),b)

def Scope(+n: Nat, c: Nat) -> Data:
  {Bool.or(Nat.is_le(n,Site.base()),Nat.is_le(n,Z.twice(1n+c))) == True{} : Bool}

def enough(+n: Nat, +c: Nat, +size: Nat, guard: Scope(n,c), a: W.Less(Site.base(),1n+size),
           b: W.Less(Z.twice(1n+c),size)) -> W.Less(n,1n+size):
  cover(n,Site.base(),Z.twice(1n+c),size,Nat.is_le(n,Site.base()),{==},guard,a,b)
