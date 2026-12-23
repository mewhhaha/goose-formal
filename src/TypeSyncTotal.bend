import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Bucket.bend as M
import ./ClassInvariant.bend as C
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Groups.bend as F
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

def Ready(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat) -> Data:
  +Sigma<{S.rows(b) == n : Nat}, _ => +Sigma<{Nat.is_lt(n,S.rows(t)) == True{} : Bool}, _ => +Sigma<{Z.high(30n,S.rows(t)) == False{} : Bool}, _ =>
    {Bool.or(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),S.beneath(a,n,1n,False{})) == True{} : Bool}>>>

# The append loop starts behind the last indexed type.
def adds(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
         +guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +x: Y.Index, +size: Nat, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
         +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,n,size,n)) ->
  {X.adds(guard,1n+S.rows(t),S.Exact{},R.full(t,n,x)) ==
   R.full(t,S.rows(t),Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,x,n)) : S.Value}:
  +k = S.shortfall(n,S.rows(t))
  +goal = R.full(t,S.rows(t),Y.appended(k,w,p,s,z,t,x,n))
  +sum : {Nat.add(k,n) == S.rows(t) : Nat} = Equal.trans(Nat,Nat.add(k,n),Nat.add(n,k),S.rows(t),A.swap(k,n),E.filled(n,S.rows(t),row))
  %sum : {X.adds(guard,1n+_,S.Exact{},R.full(t,n,x)) == goal : S.Value}
  P.appends(w,p,s,z,same,k,n,guard,t,x,n,size,sum,few,some,kept)

def more(a: Nat, n: Nat, i: Nat, row: {Nat.is_lt(i,n) == True{} : Bool}, stay: {Nat.is_lt(a,n) == False{} : Bool}) ->
  {S.bit(Cmp.is_gt(Nat.cmp(a,0n))) == S.bit(True{}) : S.Value}:
  match a n:
    case 1n+k _: {==}
    case 0n 0n: L.conflict({S.bit(False{}) == S.bit(True{}) : S.Value},R.nothing(i,row))
    case 0n 1n+m: L.conflict({S.bit(False{}) == S.bit(True{}) : S.Value},Equal.sym(Bool,True{},False{},stay))

def enough(top: Bool, +a: Nat, +n: Nat, +i: Nat, row: {Nat.is_lt(i,n) == True{} : Bool}, stay: {Cmp.is_lt(Z.order(top,False{},a,n)) == False{} : Bool}) ->
  {S.bit(Cmp.is_gt(Z.order(top,False{},a,0n))) == S.bit(True{}) : S.Value}:
  match top:
    case True{}: L.conflict({S.bit(False{}) == S.bit(True{}) : S.Value},Equal.sym(Bool,True{},False{},stay))
    case False{}: more(a,n,i,row,stay)

# Without a rebuild there is a bucket for every type.
def large(+a: Nat, +n: Nat, +i: Nat, +row: {Nat.is_lt(i,n) == True{} : Bool}, +few: {Z.high(63n,n) == False{} : Bool},
          +stay: {Cmp.is_lt(Z.compare(a,n)) == False{} : Bool}) ->
  {S.bit(Cmp.is_gt(Z.compare(a,0n))) == S.bit(True{}) : S.Value}:
  enough(Z.high(63n,a),a,n,i,row,%few : {Cmp.is_lt(Z.order(Z.high(63n,a),_,a,n)) == False{} : Bool} stay)

def carried(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
            +guard: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index, +size: Nat, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
            +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,n,size,n)) ->
  {S.chain(R.full(t,n,x), +r => X.adds(guard,1n+S.rows(t),S.Exact{},r)) == R.full(t,S.rows(t),Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,x,n)) : S.Value}:
  match x:
    case Y.Index{+a,+b}: adds(w,p,s,z,same,guard,t,n,Y.Index{a,b},size,row,few,some,kept)

# With fewer buckets than types the index is rebuilt, otherwise it is kept.
def grown(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
          small: Bool, +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
          +size: {Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))) == small : Bool}, +two: {S.rows(b) == n : Nat}, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
          +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +kept: {Bool.or(small,S.beneath(a,n,1n,False{})) == True{} : Bool}) ->
  {S.chain(S.choose(S.bit(small),X.rebuilt(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),K.full(t,n,S.Table{a},S.Table{b})), +r => X.adds(guard,1n+S.rows(t),S.Exact{},r)) ==
   R.full(t,S.rows(t),Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Bool.pick(Y.Index,small,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),Y.Index{a,b}),n)) : S.Value}:
  match small:
    case True{}:
      +c = Y.capacity(S.rows(t),S.rows(t),1024n)
      +x = Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n)
      %Equal.sym(S.Value,X.rebuilt(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),R.full(t,n,x),rebuilds(guard,t,n,a,b,row,few,two)) :
        {S.chain(_, +r => X.adds(guard,1n+S.rows(t),S.Exact{},r)) == R.full(t,S.rows(t),Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,x,n)) : S.Value}
      carried(w,p,s,z,same,guard,t,n,x,c,row,few,signs(c,S.rows(t),capacity(S.rows(t),few)),
        P.tables(n,Y.Index{Y.buckets(S.rows(t)),b},0n,c,n,n,A.right_zero(n),based(c,b,n,two)))
    case False{}:
      carried(w,p,s,z,same,guard,t,n,Y.Index{a,b},S.rows(a),row,few,large(S.rows(a),S.rows(t),n,row,E.above(33n,30n,S.rows(t),few),size),(kept,({==},two)))

def zero(x: Nat, ok: {Nat.is_eq(x,0n) == True{} : Bool}) -> {Nat.is_ne(x,0n) == False{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+k: L.conflict({Nat.is_ne(1n+k,0n) == False{} : Bool},ok)

def twice(n: Nat, +x: Nat, some: {Nat.is_lt(0n,n) == True{} : Bool}) -> {Nat.is_eq(Nat.add(Z.twice(n),x),0n) == False{} : Bool}:
  match n:
    case 0n: L.conflict({Nat.is_eq(x,0n) == False{} : Bool},some)
    case 1n+k: {==}

def doubled(n: Nat, some: {Nat.is_lt(0n,n) == True{} : Bool}) -> {Nat.is_lt(0n,Z.twice(n)) == True{} : Bool}:
  match n:
    case 0n: some
    case 1n+k: {==}

def plain(w: Nat, +m: Nat) -> {Nat.is_lt(0n,B.shift(w,1n+m)) == True{} : Bool}:
  match w:
    case 0n: {==}
    case 1n+ +j: doubled(B.shift(j,1n+m),plain(j,m))

def raised(w: Nat, +m: Nat, +x: Nat) -> {Nat.is_eq(Nat.add(B.shift(w,1n+m),x),0n) == False{} : Bool}:
  match w:
    case 0n: {==}
    case 1n+ +j: twice(B.shift(j,1n+m),x,plain(j,m))

def unfilled(sign: Bool, +w: Nat, +e: Nat, +x: Nat, ok: {Nat.is_eq(B.fill(sign,w,1n+e,x),0n) == True{} : Bool}) -> {Nat.is_ne(x,0n) == False{} : Bool}:
  match sign:
    case True{}: L.conflict({Nat.is_ne(x,0n) == False{} : Bool},%raised(w,Z.twice(Z.mask(e)),x) : {_ == True{} : Bool} ok)
    case False{}: zero(x,ok)

# A length without bits above the lowest thirty.
def short(+n: Nat, ok: {Nat.is_eq(S.signed_shift(n,30n),0n) == True{} : Bool}) -> {Z.high(30n,n) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(30n,n),Nat.is_ne(B.high(30n,n),0n),F.large(30n,n)) : {_ == False{} : Bool}
  unfilled(Z.high(63n,n),34n,29n,B.high(30n,n),ok)

def ored(x: Bool, y: Bool, ok: {S.binary(S.Or{},S.Exact{},S.bit(x),S.bit(y)) == S.bit(True{}) : S.Value}) -> {Bool.or(x,y) == True{} : Bool}:
  match x y:
    case True{} _: {==}
    case False{} _: L.truly(y,ok)

def Small(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(S.signed_shift(S.rows(t),30n),0n)),
    S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bit(S.beneath(a,n,1n,False{}))))

def Rest(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(S.rows(b),n)),
    S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(n,S.rows(t))),Small(t,a,n)))

def fourth(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +two: {S.rows(b) == n : Nat}, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
           both: {Nat.is_eq(S.signed_shift(S.rows(t),30n),0n) == True{} : Bool} &
             {S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bit(S.beneath(a,n,1n,False{}))) == S.bit(True{}) : S.Value}) -> Ready(t,a,b,n):
  (few,kept) = both
  (two,(row,(short(S.rows(t),few),ored(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),S.beneath(a,n,1n,False{}),kept))))

def third(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +two: {S.rows(b) == n : Nat},
          both: {Nat.is_lt(n,S.rows(t)) == True{} : Bool} & {Small(t,a,n) == S.bit(True{}) : S.Value}) -> Ready(t,a,b,n):
  (row,rest) = both
  fourth(t,a,b,n,two,row,L.anded(Nat.is_eq(S.signed_shift(S.rows(t),30n),0n),
    S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),S.bit(S.beneath(a,n,1n,False{}))),rest))

def second(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           both: {Nat.is_eq(S.rows(b),n) == True{} : Bool} & {S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(n,S.rows(t))),Small(t,a,n)) == S.bit(True{}) : S.Value}) -> Ready(t,a,b,n):
  (two,rest) = both
  third(t,a,b,n,C.index(S.rows(b),n,two),L.anded(Nat.is_lt(n,S.rows(t)),Small(t,a,n),rest))

def ready(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, ok: {Rest(t,a,b,n) == S.bit(True{}) : S.Value}) -> Ready(t,a,b,n):
  second(t,a,b,n,L.anded(Nat.is_eq(S.rows(b),n),S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(n,S.rows(t))),Small(t,a,n)),ok))

def apart(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
          +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, ok: Ready(t,a,b,n)) ->
  {S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),X.rebuilt(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),K.full(t,n,S.Table{a},S.Table{b})),
     +r => X.adds(guard,1n+S.rows(t),S.Exact{},r)) ==
   R.full(t,S.rows(t),Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Bool.pick(Y.Index,Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),Y.Index{a,b}),n)) : S.Value}:
  (two,(row,(few,kept))) = ok
  grown(w,p,s,z,same,Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),guard,t,a,b,n,{==},two,row,few,kept)

# The law on the source: the index is synchronized, the types stay the same.
def synced(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
           equal: Bool, +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           +is_equal: {Nat.is_eq(n,S.rows(t)) == equal : Bool}, +ok: {S.binary(S.Or{},S.Exact{},S.bit(equal),Rest(t,a,b,n)) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(equal),K.full(t,n,S.Table{a},S.Table{b}),
     S.chain(S.choose(S.bit(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),X.rebuilt(guard,1n+S.rows(t),S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),K.full(t,n,S.Table{a},S.Table{b})),
       +r => X.adds(guard,1n+S.rows(t),S.Exact{},r))) ==
   R.full(t,S.rows(t),Bool.pick(Y.Index,equal,Y.Index{a,b},
     Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Bool.pick(Y.Index,Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),Y.Index{a,b}),n))) : S.Value}:
  match equal:
    case True{}: %C.index(n,S.rows(t),is_equal) : {K.full(t,n,S.Table{a},S.Table{b}) == K.full(t,_,S.Table{a},S.Table{b}) : S.Value} {==}
    case False{}: apart(w,p,s,z,same,guard,t,a,b,n,ready(t,a,b,n,ok))

def recorded(+t: List<&2,List<&2,Nat>>, x: Y.Index) -> {R.full(t,S.rows(t),x) == S.Good{Y.record(t,x)} : S.Value}:
  match x:
    case Y.Index{a,b}: {==}

def updated(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z),
            +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {X.whole(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))} : S.Value}:
  %recorded(t,Y.synced(w,p,s,z,t,a,b,n)) : {X.whole(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == _ : S.Value}
  synced(w,p,s,z,same,Nat.is_eq(n,S.rows(t)),guard,t,a,b,n,{==},ok)

def whole(+guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {X.whole(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == S.Good{Y.record(t,Y.synced(64n,B.value(M.prime()),B.value(M.seed()),0n,t,a,b,n))} : S.Value}:
  updated(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),guard,t,a,b,n,ok)

def agreed(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {X.whole(True{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  Equal.trans(S.Value,X.whole(True{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))},X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),
    updated(w,p,s,z,same,True{},t,a,b,n,ok),
    Equal.sym(S.Value,X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))},updated(w,p,s,z,same,False{},t,a,b,n,ok)))

# Checking the condition of type_link before its calls changes nothing.
def guarded(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {X.whole(True{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  agreed(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),t,a,b,n,ok)

def results(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +run: S.Value, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
            +model: {run == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {run == S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))} : S.Value}:
  Equal.trans(S.Value,run,X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))},
    model,updated(w,p,s,z,same,False{},t,a,b,n,ok))

def answers(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +run: S.Value, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
            +model: {run == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  (Y.record(t,Y.synced(w,p,s,z,t,a,b,n)),results(w,p,s,z,same,run,t,a,b,n,model,ok))

# The law for any run that agrees with the source.
def result(+run: S.Value, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           +model: {run == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {run == S.Good{Y.record(t,Y.synced(64n,B.value(M.prime()),B.value(M.seed()),0n,t,a,b,n))} : S.Value}:
  results(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),run,t,a,b,n,model,ok)

def answer(+run: S.Value, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           +model: {run == X.whole(False{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  answers(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),run,t,a,b,n,model,ok)
