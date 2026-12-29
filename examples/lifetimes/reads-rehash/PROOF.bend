import Base
import ./Bounds.bend as A
import ./BucketIndex.bend as I
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./ReadBuckets.bend as R
import ./ReadCalls.bend as Calls
import ./ReadCapacity.bend as Q
import ./RehashBounds.bend as U
import ./Requires.bend as Entry
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def few(b: Bool, ok: {S.bit(Bool.not(b)) == S.bit(True{}) : S.Value}) -> {b == False{} : Bool}:
  match b:
    case True{}: Empty.absurd({True{} == False{} : Bool},I.impossible(ok))
    case False{}: {==}

def active(+w: Nat, small: U.Small(1n+w)) -> R.Above(1n+w):
  +c : Nat = 1n+w
  %Equal.sym(Bool,Z.high(63n,c),False{},E.above(31n,32n,c,small)) :
    {S.bit(Cmp.is_gt(Z.order(_,False{},c,0n))) == S.bit(True{}) : S.Value}
  {==}

def post(v: S.Value, old: S.Value) -> S.Value:
  S.bind(S.bind(v,+p => S.bind(p,+r => S.apply(~S.pair,S.member(r,17n),S.member(r,37n)))),
    +p => S.bind(S.update(S.first(p),old,17n),+next => S.bind(S.update(S.second(p),next,37n),+out => out)))

def scan(+xs: Rows(), hs: Rows(), +v: S.Value, +c: Nat) -> S.Value:
  +n = S.length(S.member(v,17n))
  post(S.seq(S.word(0n),S.seq(n,M.loop0_1(1n+S.rows(xs),v,R.record(xs,hs),S.word(c),S.word(c),S.word(0n),n))),v)

def resize(+xs: Rows(), hs: Rows(), c: Nat, fill: S.Value) -> S.Value:
  S.chain(S.update(fill,R.record(xs,[]),37n),+v => scan(xs,hs,v,c))

def resized(+xs: Rows(), +hs: Rows(), +count: S.Value) -> S.Value:
  S.chain(S.bind(count,+v => S.bind(v,+w => w)),+d =>
    S.bind(d,+c => S.chain(S.update(S.clear(S.table(hs)),R.record(xs,hs),37n),+r =>
      S.chain(S.update(S.apply(~S.fit,S.member(r,37n),S.apply(~S.pair,c,S.Good{S.PendingRow{[S.Ones{32n}]}})),r,37n),
        +out => post(S.seq(S.word(0n),S.seq(S.length(S.member(out,17n)),
          M.loop0_1(1n+S.rows(xs),out,R.record(xs,hs),c,d,S.word(0n),S.length(S.member(out,17n))))),out)))))

def committed(x: R.Relinked, xs: Rows(), hs: Rows()) ->
  {post(R.out(x),R.record(xs,hs)) == R.out(x) : S.Value}:
  match x:
    case R.Relinked{ys,ts}: {==}

def concluded(+xs: Rows(), +c: Nat, +v: S.Value, done: R.Final(S.rows(xs),xs,L.fresh(c),c,0n,v)) ->
  L.Rehashed(xs,c,post(v,R.record(xs,L.fresh(c)))):
  (x,same,follow) = done
  +x = x
  (x,
    %Equal.sym(S.Value,v,R.out(x),same) : {post(_,R.record(xs,L.fresh(c))) == R.out(x) : S.Value}
    committed(x,xs,L.fresh(c)),follow)

def fit(+c: Nat, +small: U.Small(c), +more: {Nat.is_lt(0n,c) == True{} : Bool}) ->
  {S.fit_rows([],c,[S.Ones{32n}]) == S.table(L.fresh(c)) : S.Value}:
  %Equal.sym(S.Value,S.fit_rows([],c,[S.Ones{32n}]),S.table(E.filled_rows(S.Ones{32n},[],c)),E.fit_one(S.Ones{32n},[],c,small,more)) :
    {_ == S.table(L.fresh(c)) : S.Value}
  %E.filled(0n,c,more) : {S.table(E.filled_rows(S.Ones{32n},[],c)) == S.table(L.fresh(_)) : S.Value}
  {==}

def enough(+xs: Rows(), +hs: Rows(), +c: Nat, +small: U.Small(c), low: U.Few(S.rows(xs)),
           ok: R.Above(c), more: {Nat.is_lt(0n,c) == True{} : Bool}) ->
  L.Rehashed(xs,c,resized(xs,hs,S.word(c))):
  +v = R.record(xs,L.fresh(c))
  +old = R.record(xs,hs)
  +n = S.rows(xs)
  %Equal.sym(S.Value,S.fit_rows([],c,[S.Ones{32n}]),S.table(L.fresh(c)),fit(c,small,more)) :
    L.Rehashed(xs,c,resize(xs,hs,c,_))
  concluded(xs,c,R.scan(1n+n,v,old,c,S.word(0n),n),
    R.loaded(n,xs,L.fresh(c),old,c,0n,n,low,ok,{==},E.repeated(c,[S.Ones{32n}]),A.right_zero(n)))

def finish(+xs: Rows(), +hs: Rows(), +low: U.Few(S.rows(xs)), +v: S.Value, +size: S.Value,
           same: {v == resized(xs,hs,size) : S.Value}, +c: Nat, amount: {size == S.word(c) : S.Value},
           +small: U.Small(c), ok: R.Above(c), more: {Nat.is_lt(0n,c) == True{} : Bool}) ->
  L.Rehashed(xs,c,v):
  %Equal.sym(S.Value,v,resized(xs,hs,size),same) : L.Rehashed(xs,c,_)
  %Equal.sym(S.Value,size,S.word(c),amount) : L.Rehashed(xs,c,resized(xs,hs,_))
  enough(xs,hs,c,small,low,ok,more)

def enough_here(+xs: Rows(), +hs: Rows(), +low: U.Few(S.rows(xs)),
                width: Q.Sized(Q.loop(1n+S.rows(xs),Q.record(xs,hs),1024n)),
                shape: {M.run(xs,hs) == resized(xs,hs,Q.loop(1n+S.rows(xs),Q.record(xs,hs),1024n)) : S.Value}) ->
  L.Rebuilt(xs,hs,M.run(xs,hs)):
  (w,same,small) = width
  +w = w
  +same = same
  +small = small
  (w,same,small,
    finish(xs,hs,low,M.run(xs,hs),Q.loop(1n+S.rows(xs),Q.record(xs,hs),1024n),shape,
      1n+w,same,small,active(w,small),{==}))

def L.rebuild(xs,hs,ok):
  +low = few(Z.high(31n,S.rows(xs)),ok)
  enough_here(xs,hs,low,Q.start(xs,hs,low),{==})

def total(v: S.Value) -> Type:
  &answer:S.Atom -> {v == S.Good{answer} : S.Value}

def witness(+v: S.Value, x: R.Relinked, done: {v == R.out(x) : S.Value}) -> total(v):
  match x:
    case R.Relinked{+ys,+ts}:
      (S.Field{17n,S.Table{ys},S.Field{37n,S.Table{ts},S.EmptyRecord{}}},done)

def checked(+xs: Rows(), +hs: Rows(), +v: S.Value, result: L.Rebuilt(xs,hs,v)) -> total(v):
  (w,size,small,x,done,trace) = result
  witness(v,x,done)

def Safety.total(xs,hs,ok):
  checked(xs,hs,M.run(xs,hs),L.rebuild(xs,hs,ok))

def Safety.satisfiable():
  ([[0n,0n,0n,0n],[0n,0n,0n,0n]],([],{==}))

def called(+xs: Rows(), +hs: Rows(), width: Q.Sized(Q.loop(1n+S.rows(xs),Q.record(xs,hs),1024n))) ->
  {G.eval(K.enforce(C.tree(),Entry.rules()),C.inputs(xs,hs),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,hs),S.Exact{}) : S.Value}:
  (w,same,small) = width
  +w = w
  Calls.calls(xs,hs,1n+w,same,active(w,small))

def Safety.calls(xs,hs,ok):
  called(xs,hs,Q.start(xs,hs,few(Z.high(31n,S.rows(xs)),ok)))

def translation(+xs: Rows(), +hs: Rows()) -> {M.run(xs,hs) == G.eval(C.tree(),C.inputs(xs,hs),S.Exact{}) : S.Value}:
  Agreement.translation(xs,hs)
