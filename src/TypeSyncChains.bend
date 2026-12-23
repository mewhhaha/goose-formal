import Base
import ./Bounds.bend as A
import ./ClassInvariant.bend as I
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./TypeChains.bend as C
import ./TypeLinkResult.bend as L
import ./TypeSync.bend as Y
import ./TypeSyncLoops.bend as P
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as N
import ./TypeSyncTotal.bend as T

def step(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +size: Nat, +count: Nat, +ok: {Y.chained(a,b,i) == True{} : Bool}, +row: {Nat.is_lt(i,count) == True{} : Bool},
         +few: {Z.high(63n,i) == False{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, kept: R.Kept(Y.Index{a,b},i,size,count)) ->
  {Y.chained_in(Y.put(a,b,i),1n+i) == True{} : Bool}:
  (tails,(one,two)) = kept
  C.put(a,b,i,ok,R.slotted(a,b,i,%Equal.sym(Nat,S.rows(a),size,one) : {S.bit(Cmp.is_gt(Z.compare(_,0n))) == S.bit(True{}) : S.Value} some),
    %Equal.sym(Nat,S.rows(b),count,two) : {Nat.is_lt(i,_) == True{} : Bool} row,few)

def relinked(k: Nat, x: Y.Index, +i: Nat, +n: Nat, +size: Nat, +sum: {Nat.add(k,i) == n : Nat}, +few: {Z.high(63n,n) == False{} : Bool},
             +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,i,size,n), +ok: {Y.chained_in(x,i) == True{} : Bool}) ->
  {Y.chained_in(Y.relinked(k,x,i),n) == True{} : Bool}:
  match k x:
    case 0n Y.Index{+a,+b}: %sum : {Y.chained(a,b,_) == True{} : Bool} ok
    case 1n+ +j Y.Index{+a,+b}:
      +row = P.before(j,i,n,sum)
      relinked(j,Y.put(a,b,i),1n+i,n,size,P.next(j,i,n,sum),few,some,P.after(a,b,i,size,n,kept),
        step(a,b,i,size,n,ok,row,R.shrunk(63n,i,n,row,few),some,kept))

def extended(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: Nat, +i: Nat, +size: Nat, kept: R.Kept(Y.Index{a,b},i,size,i), ok: {Y.chained(a,b,i) == True{} : Bool}) ->
  {Y.chained(a,Y.linked(b,h),i) == True{} : Bool}:
  (tails,(one,two)) = kept
  %Equal.sym(Bool,Y.chained(a,Y.linked(b,h),i),Y.chained(a,b,i),C.long(a,b,i,h,%Equal.sym(Nat,S.rows(b),i,two) : {Nat.is_lt(i,1n+_) == True{} : Bool} E.last(i))) : {_ == True{} : Bool}
  ok

def appended(k: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat, +t: List<&2,List<&2,Nat>>, x: Y.Index, +i: Nat, +n: Nat, +size: Nat, +sum: {Nat.add(k,i) == n : Nat}, +few: {Z.high(63n,n) == False{} : Bool},
             +some: {S.bit(Cmp.is_gt(Z.compare(size,0n))) == S.bit(True{}) : S.Value}, +kept: R.Kept(x,i,size,i), +ok: {Y.chained_in(x,i) == True{} : Bool}) ->
  {Y.chained_in(Y.appended(k,w,p,s,z,t,x,i),n) == True{} : Bool}:
  match k x:
    case 0n Y.Index{+a,+b}: %sum : {Y.chained(a,b,_) == True{} : Bool} ok
    case 1n+ +j Y.Index{+a,+b}:
      +row = P.before(j,i,n,sum)
      +h = Y.mixed(w,p,s,S.row_at(t,i),z)
      appended(j,w,p,s,z,t,Y.put(a,Y.linked(b,h),i),1n+i,n,size,P.next(j,i,n,sum),few,some,P.grown(a,b,h,i,size,kept),
        step(a,Y.linked(b,h),i,size,1n+i,extended(a,b,h,i,size,kept,ok),E.last(i),R.shrunk(63n,i,n,row,few),some,P.extended(a,b,h,i,1n+i,size,{==},kept)))

def empty_row(c: Nat, k: Nat, +w: Nat, inside: {Nat.is_lt(k,c) == True{} : Bool}) -> {S.row_at(S.repeated_cells(c,[S.Ones{w},S.Ones{w}]),k) == [Z.mask(w),Z.mask(w)] : List<&2,Nat>}:
  match c k:
    case 0n +j: L.conflict({[] == [Z.mask(w),Z.mask(w)] : List<&2,Nat>},R.nothing(j,inside))
    case 1n+i 0n: {==}
    case 1n+i 1n+j: empty_row(i,j,w,inside)

def cleared(m: Nat, +c: Nat, +w: Nat, +b: List<&2,List<&2,Nat>>, +none: {Z.high(63n,Z.mask(w)) == True{} : Bool}, +fits: {Nat.is_lt(m,1n+c) == True{} : Bool}) ->
  {Y.ends(m,0n,S.repeated_cells(c,[S.Ones{w},S.Ones{w}]),b) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+ +k:
      +a = S.repeated_cells(c,[S.Ones{w},S.Ones{w}])
      R.both(C.Ends(k,0n,a,b),Y.ends(k,0n,a,b),
        %Equal.sym(List<&2,Nat>,S.row_at(a,k),[Z.mask(w),Z.mask(w)],empty_row(c,k,w,fits)) :
          {Bool.and(Z.high(63n,S.cell(_,0n)),Z.high(63n,S.cell(_,1n))) == True{} : Bool}
        R.both(Z.high(63n,Z.mask(w)),Z.high(63n,Z.mask(w)),none,none),
        cleared(k,c,w,b,none,R.later(k,c,fits)))

# Empty buckets chain no rows.
def fresh(+c: Nat, +b: List<&2,List<&2,Nat>>) -> {Y.chained(S.repeated_cells(c,T.cells()),b,0n) == True{} : Bool}:
  R.both(Y.ends(S.rows(S.repeated_cells(c,T.cells())),0n,S.repeated_cells(c,T.cells()),b),True{},
    %Equal.sym(Nat,S.rows(S.repeated_cells(c,T.cells())),c,E.repeated(c,T.cells())) : {Y.ends(_,0n,S.repeated_cells(c,T.cells()),b) == True{} : Bool}
    cleared(c,c,64n,b,G.highest(63n),E.last(c)),{==})

def missing(+n: Nat, +t: Nat, row: {Nat.is_lt(n,t) == True{} : Bool}) -> {Nat.add(S.shortfall(n,t),n) == t : Nat}:
  Equal.trans(Nat,Nat.add(S.shortfall(n,t),n),Nat.add(n,S.shortfall(n,t)),t,A.swap(S.shortfall(n,t),n),E.filled(n,t,row))

def rebuilt(+n: Nat, +c: Nat, +b: List<&2,List<&2,Nat>>, +two: {S.rows(b) == n : Nat}, +few: {Z.high(63n,n) == False{} : Bool},
            +some: {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}) ->
  {Y.chained_in(Y.relinked(n,Y.Index{S.repeated_cells(c,T.cells()),b},0n),n) == True{} : Bool}:
  relinked(n,Y.Index{S.repeated_cells(c,T.cells()),b},0n,n,c,A.right_zero(n),few,some,T.based(c,b,n,two),fresh(c,b))

def based(small: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat,
          +size: {Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))) == small : Bool}, +two: {S.rows(b) == n : Nat}, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
          +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +kept: {Bool.or(small,S.beneath(a,n,1n,False{})) == True{} : Bool}, +ok: {Bool.or(small,Y.chained(a,b,n)) == True{} : Bool}) ->
  {Y.chained_in(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Bool.pick(Y.Index,small,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),Y.Index{a,b}),n),S.rows(t)) == True{} : Bool}:
  match small:
    case True{}:
      +c = Y.capacity(S.rows(t),S.rows(t),1024n)
      +some = T.signs(c,S.rows(t),T.capacity(S.rows(t),few))
      appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),n,S.rows(t),c,missing(n,S.rows(t),row),E.above(33n,30n,S.rows(t),few),some,
        P.tables(n,Y.Index{Y.buckets(S.rows(t)),b},0n,c,n,n,A.right_zero(n),T.based(c,b,n,two)),
        rebuilt(n,c,b,two,R.shrunk(63n,n,S.rows(t),row,E.above(33n,30n,S.rows(t),few)),some))
    case False{}:
      +high = E.above(33n,30n,S.rows(t),few)
      appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.Index{a,b},n,S.rows(t),S.rows(a),missing(n,S.rows(t),row),high,
        T.large(S.rows(a),S.rows(t),n,row,high,size),(kept,({==},two)),ok)

def ready(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat, both: T.Ready(t,a,b,n),
          +ok: {Bool.or(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),Y.chained(a,b,n)) == True{} : Bool}) ->
  {Y.chained_in(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.based(t,a,b,n),n),S.rows(t)) == True{} : Bool}:
  (two,(row,(few,kept))) = both
  based(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),t,a,b,n,w,p,s,z,{==},two,row,few,kept,ok)

def updated(equal: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat, same: {Nat.is_eq(n,S.rows(t)) == equal : Bool},
            +allowed: {S.binary(S.Or{},S.Exact{},S.bit(equal),T.Rest(t,a,b,n)) == S.bit(True{}) : S.Value},
            +ok: {Bool.or(Bool.and(Bool.not(equal),Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),Y.chained(a,b,n)) == True{} : Bool}) ->
  {Y.chained_in(Bool.pick(Y.Index,equal,Y.Index{a,b},Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.based(t,a,b,n),n)),S.rows(t)) == True{} : Bool}:
  match equal:
    case True{}: %I.index(n,S.rows(t),same) : {Y.chained(a,b,_) == True{} : Bool} ok
    case False{}: ready(t,a,b,n,w,p,s,z,T.ready(t,a,b,n,allowed),ok)

# The update leaves every type in the chain of its hash.
def synced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat,
           +allowed: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}, +ok: {Y.tidy(t,a,b,n) == True{} : Bool}) ->
  {Y.chained_in(Y.synced(w,p,s,z,t,a,b,n),S.rows(t)) == True{} : Bool}:
  updated(Nat.is_eq(n,S.rows(t)),t,a,b,n,w,p,s,z,{==},allowed,ok)
