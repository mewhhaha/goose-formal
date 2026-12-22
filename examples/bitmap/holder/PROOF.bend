import Base
import ./BitmapMask.bend as H
import ./BitmapMath.bend as N
import ./Bits.bend as B
import ./Bounds.bend as A
import ./LAWS.bend as L
import ./Model.bend as M
import ./ProbeTable.bend as P
import ./Residue.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./Trailing.bend as D

def permitted(+neg: Bool,x: Nat,ok: T.Active(S.bit(Cmp.is_ge(Z.order(neg,False{},x,0n))))) ->
  A.Truth(Bool.not(neg)):
  match neg:
    case False{}: Unit{}
    case True{}: match ok:

def fit(+x: Nat,ok: {S.bit(Cmp.is_ge(Z.compare(x,0n))) == S.bit(True{}) : S.Value}) ->
  Z.Below(x,Z.weight(63n)):
  R.below(x,Z.weight(63n),%Z.within(63n,x) : A.Truth(_)
    permitted(Z.high(63n,x),x,T.yes(S.bit(Cmp.is_ge(Z.compare(x,0n))),ok)))

def read(take: Bool,inside: Bool,word: Nat,count: S.Value) -> Maybe<&2,Bool>:
  S.predicate(S.choose(S.bit(take),S.binary(S.Ne{},S.Exact{},
    S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(word)),
      S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),count))),
    S.word(0n)),S.bit(False{})))

# The checked conversion to a six-bit shift count cannot fail. The
# extracted cast and the machine's masked shift both keep these bits.
def bit(+word: Nat,+cell: Nat) ->
  {read(True{},True{},word,S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,cell,63n)))) ==
    Some{L.marked(word,B.low(6n,cell))} : Maybe<&2,Bool>}:
  %D.count(cell) : {read(True{},True{},word,S.within(Bool.not(_),S.word(B.masked(64n,cell,63n)))) ==
    Some{L.marked(word,B.low(6n,cell))} : Maybe<&2,Bool>}
  %H.count(cell) : {read(True{},True{},word,S.word(B.masked(64n,cell,63n))) ==
    Some{L.marked(word,_)} : Maybe<&2,Bool>}
  {==}

def checked(+order: Cmp,+word: Nat,+cell: Nat) ->
  {read(Cmp.is_lt(order),Cmp.is_lt(order),word,
      S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,cell,63n)))) ==
    Some{Bool.and(Cmp.is_lt(order),L.marked(word,B.low(6n,cell)))} : Maybe<&2,Bool>}:
  match order:
    case LT{}: bit(word,cell)
    case EQ{}: {==}
    case GT{}: {==}

# A concrete array length fits u32. Keep the signed guard exact even
# for abstract lists too long to represent as a positive i64.
def guard(+huge: Bool,+i: Nat,+n: Nat,+word: Nat,+cell: Nat) ->
  {read(Cmp.is_lt(Z.order(False{},huge,i,n)),Nat.is_lt(i,n),word,
      S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,cell,63n)))) ==
    Some{Bool.and(Bool.not(huge),Bool.and(Nat.is_lt(i,n),L.marked(word,B.low(6n,cell))))} : Maybe<&2,Bool>}:
  match huge:
    case True{}: {==}
    case False{}: checked(Nat.cmp(i,n),word,cell)

def L.lookup(xs,cell,allowed):
  +xs = xs
  +cell = cell
  +allowed = allowed
  +i = B.high(6n,cell)
  +n = S.rows(xs)
  +k = S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,cell,63n)))
  %Equal.sym(Nat,S.signed_shift(cell,6n),i,N.down(cell,fit(cell,allowed))) :
    {read(Cmp.is_lt(Z.compare(_,n)),Nat.is_lt(_,n),S.cell(S.row_at(xs,_),0n),k) ==
      Some{L.member(xs,cell)} : Maybe<&2,Bool>}
  %Equal.sym(Bool,Z.high(63n,i),False{},P.sign(63n,i,N.quotient(cell,fit(cell,allowed)))) :
    {read(Cmp.is_lt(Z.order(_,Z.high(63n,n),i,n)),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n),k) ==
      Some{L.member(xs,cell)} : Maybe<&2,Bool>}
  guard(Z.high(63n,n),i,n,S.cell(S.row_at(xs,i),0n),cell)

def missing(+huge: Bool) -> {Bool.and(Bool.not(huge),False{}) == False{} : Bool}:
  match huge:
    case True{}: {==}
    case False{}: {==}

def L.outside(xs,cell,allowed,past):
  +xs = xs
  +cell = cell
  +i = B.high(6n,cell)
  +n = S.rows(xs)
  %Equal.sym(Maybe<&2,Bool>,M.run(xs,cell),Some{L.member(xs,cell)},L.lookup(xs,cell,allowed)) :
    {_ == Some{False{}} : Maybe<&2,Bool>}
  %Equal.sym(Bool,Nat.is_lt(i,n),False{},past) :
    {Some{Bool.and(Bool.not(Z.high(63n,n)),Bool.and(_,L.marked(S.cell(S.row_at(xs,i),0n),B.low(6n,cell))))} ==
      Some{False{}} : Maybe<&2,Bool>}
  %missing(Z.high(63n,n)) : {Some{Bool.and(Bool.not(Z.high(63n,n)),False{})} == Some{_} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,cell,allowed):
  +xs = xs
  +cell = cell
  (L.member(xs,cell),L.lookup(xs,cell,allowed))

def Safety.satisfiable():
  ([],0n,{==})
