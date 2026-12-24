import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./BucketIndex.bend as J
import ./Bucket.bend as M
import ./ClassInvariant.bend as C
import ./Enlarge.bend as E
import ./Residue.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeIndex.bend as I
import ./TypeIndexLink.bend as K
import ./TypeSync.bend as Y
import ./TypeSyncChains.bend as D
import ./TypeSyncLoops.bend as P
import ./TypeSyncResult.bend as R
import ./TypeSyncSource.bend as Source
import ./TypeSyncTotal.bend as T

# Read the head of the bucket that a hash selects, next to the record that
# the update of the index leaves.
def bucket(+policy: S.Policy, +h: S.Value, +r: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},policy,h,S.calculate(S.Minus{},False{},policy,S.length(S.member(r,16n)),S.word(1n)))

def answer(+policy: S.Policy, +h: S.Value, +r: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.column,S.member(r,16n),S.apply(~S.pair,bucket(policy,h,r),S.word(0n))),r)

def finding(+guard: Bool, +policy: S.Policy, +h: S.Value, +r: S.Value) -> S.Value:
  S.chain(Source.updated(guard,policy,r), +s => answer(policy,h,s))

# The result in terms of the index: the hash h and the synced index x.
def head(+h: Nat, x: Y.Index) -> Nat:
  match x:
    case Y.Index{+a,b}: S.cell(S.row_at(a,B.masked(64n,h,S.difference(64n,S.rows(a),1n))),0n)

def found(+types: List<&2,List<&2,Nat>>, +h: Nat, +x: Y.Index) -> S.Value:
  S.pair(S.Word{head(h,x)},Y.record(types,x))

# There is a bucket: the index has one already, or the update of the index
# for a new type makes sure of it.
def allowed(+types: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))),S.bit(Nat.is_lt(count,S.rows(types)))),
    Y.allowed(types,a,b,count))

def split(x: Bool, y: Bool, +v: S.Value, ok: {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(x),S.bit(y)),v) == S.bit(True{}) : S.Value}) ->
  {Bool.or(x,y) == True{} : Bool} & {v == S.bit(True{}) : S.Value}:
  match x y:
    case True{} _: L.anded(True{},v,ok)
    case False{} True{}: L.anded(True{},v,ok)
    case False{} False{}: L.anded(False{},v,ok)

def Some(n: Nat) -> Data:
  {S.bit(Cmp.is_gt(Z.compare(n,0n))) == S.bit(True{}) : S.Value}

def Open(x: Y.Index) -> Data:
  match x:
    case Y.Index{a,b}: Some(S.rows(a))

def opened(x: Y.Index, +n: Nat, +size: Nat, +count: Nat, kept: R.Kept(x,n,size,count), +some: Some(size)) -> Open(x):
  match x:
    case Y.Index{+a,+b}:
      (tails,(one,two)) = kept
      %Equal.sym(Nat,S.rows(a),size,one) : Some(_) some

def based(small: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat,
          +size: {Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))) == small : Bool}, +two: {S.rows(b) == n : Nat}, +row: {Nat.is_lt(n,S.rows(t)) == True{} : Bool},
          +few: {Z.high(30n,S.rows(t)) == False{} : Bool}, +kept: {Bool.or(small,S.beneath(a,n,1n,False{})) == True{} : Bool}) ->
  Open(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Bool.pick(Y.Index,small,Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n),Y.Index{a,b}),n)):
  match small:
    case True{}:
      +c = Y.capacity(S.rows(t),S.rows(t),1024n)
      +x = Y.relinked(n,Y.Index{Y.buckets(S.rows(t)),b},0n)
      opened(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,x,n),S.rows(t),c,S.rows(t),
        D.tables(S.shortfall(n,S.rows(t)),w,p,s,z,t,x,n,S.rows(t),c,D.missing(n,S.rows(t),row),
          P.tables(n,Y.Index{Y.buckets(S.rows(t)),b},0n,c,n,n,A.right_zero(n),T.based(c,b,n,two))),
        T.signs(c,S.rows(t),T.capacity(S.rows(t),few)))
    case False{}:
      opened(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.Index{a,b},n),S.rows(t),S.rows(a),S.rows(t),
        D.tables(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.Index{a,b},n,S.rows(t),S.rows(a),D.missing(n,S.rows(t),row),(kept,({==},two))),
        T.large(S.rows(a),S.rows(t),n,row,E.above(33n,30n,S.rows(t),few),size))

def pending(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat, ready: T.Ready(t,a,b,n)) ->
  Open(Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.based(t,a,b,n),n)):
  (two,(row,(few,kept))) = ready
  based(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t))),t,a,b,n,w,p,s,z,{==},two,row,few,kept)

def held(some: Bool, +less: Bool, no: {less == False{} : Bool}, ok: {Bool.or(some,less) == True{} : Bool}) -> {S.bit(some) == S.bit(True{}) : S.Value}:
  match some:
    case True{}: {==}
    case False{}: L.conflict({S.bit(False{}) == S.bit(True{}) : S.Value},%no : {_ == True{} : Bool} ok)

def updated(equal: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat,
            +same: {Nat.is_eq(n,S.rows(t)) == equal : Bool}, +ok: {S.binary(S.Or{},S.Exact{},S.bit(equal),T.Rest(t,a,b,n)) == S.bit(True{}) : S.Value},
            +some: {Bool.or(Cmp.is_gt(Z.compare(S.rows(a),0n)),Nat.is_lt(n,S.rows(t))) == True{} : Bool}) ->
  Open(Bool.pick(Y.Index,equal,Y.Index{a,b},Y.appended(S.shortfall(n,S.rows(t)),w,p,s,z,t,Y.based(t,a,b,n),n))):
  match equal:
    case True{}:
      held(Cmp.is_gt(Z.compare(S.rows(a),0n)),Nat.is_lt(n,S.rows(t)),
        %C.index(n,S.rows(t),same) : {Nat.is_lt(n,_) == False{} : Bool} Q.same(n),some)
    case False{}: pending(t,a,b,n,w,p,s,z,T.ready(t,a,b,n,ok))

def synced(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +p: Nat, +s: Nat, +z: Nat,
           +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value},
           +some: {Bool.or(Cmp.is_gt(Z.compare(S.rows(a),0n)),Nat.is_lt(n,S.rows(t))) == True{} : Bool}) -> Open(Y.synced(w,p,s,z,t,a,b,n)):
  updated(Nat.is_eq(n,S.rows(t)),t,a,b,n,w,p,s,z,{==},ok,some)

# With a bucket the lookup reads its head.
def read_head(ok: Bool, +t: List<&2,List<&2,Nat>>, +cell: Nat, +r: S.Atom, same: {ok == True{} : Bool}) ->
  {S.apply(~S.pair,S.within(ok,S.word(cell)),S.Good{r}) == S.pair(S.Word{cell},r) : S.Value}:
  %Equal.sym(Bool,ok,True{},same) : {S.apply(~S.pair,S.within(_,S.word(cell)),S.Good{r}) == S.pair(S.Word{cell},r) : S.Value}
  {==}

def looked(+t: List<&2,List<&2,Nat>>, +h: Nat, x: Y.Index, open: Open(x)) -> {answer(S.Exact{},S.word(h),S.Good{Y.record(t,x)}) == found(t,h,x) : S.Value}:
  match x:
    case Y.Index{+a,+b}:
      +open = open
      +mask = S.difference(64n,S.rows(a),1n)
      +i = B.masked(64n,h,mask)
      +r = Y.record(t,Y.Index{a,b})
      %Equal.sym(S.Value,J.subtract(63n,S.rows(a)),S.word(mask),L.count(S.rows(a),open)) :
        {S.apply(~S.pair,S.apply(~S.column,S.table(a),S.apply(~S.pair,S.binary(S.BitAnd{64n},S.Exact{},S.word(h),_),S.word(0n))),S.Good{r}) == found(t,h,Y.Index{a,b}) : S.Value}
      read_head(Nat.is_lt(i,S.rows(a)),t,S.cell(S.row_at(a,i),0n),r,L.selected(S.rows(a),h,open))

def asks(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat) ->
  {Y.allowed(t,a,b,n) == Source.asked(K.full(t,n,S.Table{a},S.Table{b}),S.Exact{}) : S.Value}:
  {==}

def admitted(+c: S.Value, +x: S.Value, +v: S.Value, ok: {c == S.bit(True{}) : S.Value}, same: {x == v : S.Value}) -> {S.choose(c,x,S.Fault{}) == v : S.Value}:
  %Equal.sym(S.Value,c,S.bit(True{}),ok) : {S.choose(_,x,S.Fault{}) == v : S.Value}
  same

# The update succeeds, with or without the check of its condition.
def updates(guard: Bool, +w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>,
            +b: List<&2,List<&2,Nat>>, +n: Nat, +ok: {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {Source.updated(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b})) == S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))} : S.Value}:
  match guard:
    case False{}: T.updated(w,p,s,z,same,False{},t,a,b,n,ok)
    case True{}:
      admitted(Source.asked(K.full(t,n,S.Table{a},S.Table{b}),S.Exact{}),I.whole(True{},S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),
        S.Good{Y.record(t,Y.synced(w,p,s,z,t,a,b,n))},%asks(t,a,b,n) : {_ == S.bit(True{}) : S.Value} ok,T.updated(w,p,s,z,same,True{},t,a,b,n,ok))

def finds_by(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>,
             +b: List<&2,List<&2,Nat>>, +n: Nat, +h: Nat,
             both: {Bool.or(Cmp.is_gt(Z.compare(S.rows(a),0n)),Nat.is_lt(n,S.rows(t))) == True{} : Bool} & {Y.allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {finding(guard,S.Exact{},S.word(h),K.full(t,n,S.Table{a},S.Table{b})) == found(t,h,Y.synced(w,p,s,z,t,a,b,n)) : S.Value}:
  (some,sync) = both
  +sync = sync
  +x = Y.synced(w,p,s,z,t,a,b,n)
  %Equal.sym(S.Value,Source.updated(guard,S.Exact{},K.full(t,n,S.Table{a},S.Table{b})),S.Good{Y.record(t,x)},updates(guard,w,p,s,z,same,t,a,b,n,sync)) :
    {S.chain(_, +s => answer(S.Exact{},S.word(h),s)) == found(t,h,x) : S.Value}
  looked(t,h,x,synced(t,a,b,n,w,p,s,z,sync,some))

def finds(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +guard: Bool, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>,
          +b: List<&2,List<&2,Nat>>, +n: Nat, +h: Nat, ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {finding(guard,S.Exact{},S.word(h),K.full(t,n,S.Table{a},S.Table{b})) == found(t,h,Y.synced(w,p,s,z,t,a,b,n)) : S.Value}:
  finds_by(w,p,s,z,same,guard,t,a,b,n,h,split(Cmp.is_gt(Z.compare(S.rows(a),0n)),Nat.is_lt(n,S.rows(t)),Y.allowed(t,a,b,n),ok))

def results(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +guard: Bool, +run: S.Value, +key: S.Value, +h: Nat,
            +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
            model: {run == finding(guard,S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, hashed: {key == S.word(h) : S.Value},
            ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) -> {run == found(t,h,Y.synced(w,p,s,z,t,a,b,n)) : S.Value}:
  %Equal.sym(S.Value,run,finding(guard,S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})),model) : {_ == found(t,h,Y.synced(w,p,s,z,t,a,b,n)) : S.Value}
  %Equal.sym(S.Value,key,S.word(h),hashed) :
    {finding(guard,S.Exact{},_,K.full(t,n,S.Table{a},S.Table{b})) == found(t,h,Y.synced(w,p,s,z,t,a,b,n)) : S.Value}
  finds(w,p,s,z,same,guard,t,a,b,n,h,ok)

# The law for a run that agrees with the source.
def result(+guard: Bool, +run: S.Value, +key: S.Value, +h: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           model: {run == finding(guard,S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, hashed: {key == S.word(h) : S.Value},
           ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {run == found(t,h,Y.synced(64n,B.value(M.prime()),B.value(M.seed()),0n,t,a,b,n)) : S.Value}:
  results(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),guard,run,key,h,t,a,b,n,model,hashed,ok)

def answers(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +run: S.Value, +key: S.Value, +h: Nat,
            +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
            model: {run == finding(False{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, hashed: {key == S.word(h) : S.Value},
            ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  +x = Y.synced(w,p,s,z,t,a,b,n)
  (S.Pair{S.Word{head(h,x)},Y.record(t,x)},results(w,p,s,z,same,False{},run,key,h,t,a,b,n,model,hashed,ok))

def answered(+run: S.Value, +key: S.Value, +h: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
             model: {run == finding(False{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}, hashed: {key == S.word(h) : S.Value},
             ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  answers(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),run,key,h,t,a,b,n,model,hashed,ok)

# Checking the condition of the update changes nothing.
def agrees(+w: Nat, +p: Nat, +s: Nat, +z: Nat, +same: P.Hash(w,p,s,z), +key: S.Value, +h: Nat,
           +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +hashed: {key == S.word(h) : S.Value},
           +ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {finding(True{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) == finding(False{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  +one = finding(True{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b}))
  +two = finding(False{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b}))
  Equal.trans(S.Value,one,found(t,h,Y.synced(w,p,s,z,t,a,b,n)),two,results(w,p,s,z,same,True{},one,key,h,t,a,b,n,{==},hashed,ok),
    Equal.sym(S.Value,two,found(t,h,Y.synced(w,p,s,z,t,a,b,n)),results(w,p,s,z,same,False{},two,key,h,t,a,b,n,{==},hashed,ok)))

def agreed(+key: S.Value, +h: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           +hashed: {key == S.word(h) : S.Value}, +ok: {allowed(t,a,b,n) == S.bit(True{}) : S.Value}) ->
  {finding(True{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) == finding(False{},S.Exact{},key,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  agrees(64n,B.value(M.prime()),B.value(M.seed()),0n,({==},({==},({==},{==}))),key,h,t,a,b,n,hashed,ok)
