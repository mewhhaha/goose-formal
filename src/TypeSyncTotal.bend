import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Bucket.bend as M
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Residue.bend as Q
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./TypeIndex.bend as X
import ./TypeIndexLink.bend as K
import ./TypeLinkResult.bend as L
import ./TypeSync.bend as Y
import ./TypeSyncLoops.bend as P
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as N

def cells() -> List<&2,S.Cell>:
  [S.Ones{64n},S.Ones{64n}]

def vacant(k: Nat, +w: Nat, +ok: {S.prior(Z.mask(w),0n) == True{} : Bool}) -> R.Before(S.repeated_cells(k,[S.Ones{w},S.Ones{w}]),0n):
  match k:
    case 0n: {==}
    case 1n+ +j: R.both(S.prior(Z.mask(w),0n),S.beneath(S.repeated_cells(j,[S.Ones{w},S.Ones{w}]),0n,1n,False{}),ok,vacant(j,w,ok))

def negative(+x: Nat, +i: Nat, sign: {Z.high(63n,x) == True{} : Bool}) -> {S.prior(x,i) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,x),True{},sign) : {Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,i)) == True{} : Bool}
  {==}

# New buckets hold no row.
def clear(+c: Nat) -> R.Before(S.repeated_cells(c,cells()),0n):
  vacant(c,64n,negative(Z.mask(64n),0n,G.highest(63n)))

def missing(c: Nat) -> {S.shortfall(0n,c) == c : Nat}:
  match c:
    case 0n: {==}
    case 1n+k: {==}

def filled(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: Nat, fits: N.Fits(S.rows(t),c)) ->
  {S.chain(X.cleared(K.full(t,n,S.Table{a},S.Table{b})), +r => X.refilled(r,S.word(c))) == K.full(t,n,S.Table{S.repeated_cells(c,cells())},S.Table{b}) : S.Value}:
  (high,(some,enough)) = fits
  %Equal.sym(Nat,S.shortfall(0n,c),c,missing(c)) :
    {S.update(S.within(Bool.and(Bool.not(Z.high(32n,c)),Nat.is_lt(0n,c)),S.table(S.repeated_cells(_,cells()))),K.full(t,n,S.Table{Nil{}},S.Table{b}),16n) ==
     K.full(t,n,S.Table{S.repeated_cells(c,cells())},S.Table{b}) : S.Value}
  %Equal.sym(Bool,Z.high(32n,c),False{},high) :
    {S.update(S.within(Bool.and(Bool.not(_),Nat.is_lt(0n,c)),S.table(S.repeated_cells(c,cells()))),K.full(t,n,S.Table{Nil{}},S.Table{b}),16n) ==
     K.full(t,n,S.Table{S.repeated_cells(c,cells())},S.Table{b}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(0n,c),True{},some) :
    {S.update(S.within(_,S.table(S.repeated_cells(c,cells()))),K.full(t,n,S.Table{Nil{}},S.Table{b}),16n) ==
     K.full(t,n,S.Table{S.repeated_cells(c,cells())},S.Table{b}) : S.Value}
  {==}

def nonzero(c: Nat, some: {Nat.is_lt(0n,c) == True{} : Bool}) -> {S.bit(Cmp.is_gt(Nat.cmp(c,0n))) == S.bit(True{}) : S.Value}:
  match c:
    case 0n: L.conflict({S.bit(False{}) == S.bit(True{}) : S.Value},some)
    case 1n+k: {==}

def above(+c: Nat, high: {Z.high(63n,c) == False{} : Bool}, some: {Nat.is_lt(0n,c) == True{} : Bool}) ->
  {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,c),False{},high) : {S.bit(Cmp.is_gt(Z.order(_,False{},c,0n))) == S.bit(True{}) : S.Value}
  nonzero(c,some)

def based(+c: Nat, +b: List<&2,List<&2,Nat>>, +n: Nat, same: {S.rows(b) == n : Nat}) ->
  R.Kept(Y.Index{S.repeated_cells(c,cells()),b},0n,c,n):
  (clear(c),(E.repeated(c,cells()),same))

# Resize the empty buckets and put the old rows back.
def refills(+guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +c: Nat, +fits: N.Fits(S.rows(t),c),
            +some: {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
            +few: {Z.high(30n,n) == False{} : Bool}, +two: {S.rows(b) == n : Nat}) ->
  {X.filling(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b}),S.word(c)) ==
   R.full(t,n,Y.relinked(n,Y.Index{S.repeated_cells(c,cells()),b},0n)) : S.Value}:
  +goal = R.full(t,n,Y.relinked(n,Y.Index{S.repeated_cells(c,cells()),b},0n))
  +start = K.full(t,n,S.Table{S.repeated_cells(c,cells())},S.Table{b})
  %Equal.sym(S.Value,S.chain(X.cleared(K.full(t,n,S.Table{a},S.Table{b})), +r => X.refilled(r,S.word(c))),start,filled(t,n,a,b,c,fits)) :
    {S.chain(_, +r => S.bind(S.member(r,18n), +limit => X.relinks(guard,1n+S.rows(t),S.Exact{},r,S.word(0n),limit))) == goal : S.Value}
  %E.filled(n,S.rows(t),row) : {X.relinks(guard,1n+_,S.Exact{},start,S.word(0n),S.word(n)) == goal : S.Value}
  P.relinks(n,S.shortfall(n,S.rows(t)),guard,t,n,Y.Index{S.repeated_cells(c,cells()),b},0n,c,A.right_zero(n),few,some,based(c,b,n,two))

def signs(+c: Nat, +n: Nat, fits: N.Fits(n,c)) -> {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}:
  (high,(some,enough)) = fits
  above(c,E.above(31n,32n,c,high),some)

def room(+n: Nat) -> {Nat.is_lt(Nat.add(512n,n),n) == False{} : Bool}:
  N.beyond(512n,n,n,Q.same(n))

# The buckets of a rebuild, two for every type.
def capacity(+n: Nat, few: {Z.high(30n,n) == False{} : Bool}) -> N.Fits(n,Y.capacity(n,n,1024n)):
  N.capacity(n,n,511n,few,{==},room(n))

def rebuilds(+guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>,
             +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool}, +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +two: {S.rows(b) == n : Nat}) ->
  {X.rebuilt(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) ==
   R.full(t,n,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n)) : S.Value}:
  +c = Y.capacity(S.rows(t),S.rows(t),1024n)
  +fits = capacity(S.rows(t),few)
  %Equal.sym(S.Value,X.sizes(1n+S.rows(t),S.Exact{},S.table(t),S.word(1024n)),S.word(c),N.sizes(S.rows(t),t,S.rows(t),511n,{==},few,{==},room(S.rows(t)))) :
    {S.bind(_, +size => X.filling(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b}),size)) ==
     R.full(t,n,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n)) : S.Value}
  refills(guard,t,n,a,b,c,fits,signs(c,S.rows(t),fits),row,R.shrunk(30n,n,S.rows(t),row,few),two)
