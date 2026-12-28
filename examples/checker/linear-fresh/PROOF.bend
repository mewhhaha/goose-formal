import Base
import ./LoopAgreement.bend as Agreement
import ./Capture.bend as C
import ./Goose.bend as G
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./LAWS.bend as L
import ./Model.bend as M
import ./Residue.bend as R
import ./RowCursors.bend as D
import ./RowEdit.bend as Edit
import ./RowPush.bend as Push
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as T

def Rows() -> Data: List<&2,List<&2,Nat>>

def rec(xs: Rows()) -> S.Value: S.Good{L.record(xs)}

def inside(i: Nat, +tail: Nat) -> Z.Below(i,Nat.add(i,1n+tail)):
  match i:
    case 0n: Unit{}
    case 1n+j: inside(j,tail)

def end(+i: Nat, +rest: Nat, +n: Nat, same: {Nat.add(i,1n+rest) == n : Nat}) -> Z.Below(i,n):
  %same : Z.Below(i,_)
  inside(i,rest)

def inc(+i: Nat, +rest: Nat, +n: Nat, left: {Nat.add(i,1n+rest) == n : Nat}) ->
  {Nat.add(1n+i,rest) == n : Nat}:
  %A.right_succ(i,rest) : {_ == n : Nat}
  left

def same_order(neg: Bool, +i: Nat) -> {Cmp.is_lt(Z.order(neg,neg,i,i)) == False{} : Bool}:
  match neg:
    case True{}: R.same(i)
    case False{}: R.same(i)

def read(+xs: Rows(), +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(L.cell(xs,i)))

def saved(+xs: Rows(), +w: Nat, v: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(w),S.apply(~S.pair,S.word(0n),v))),rec(xs),116n)

def kept(+rest: Nat, +x: Nat, +i: Nat, +n: Nat, owner: S.Value, cursor: S.Value) -> S.Value:
  S.chain(owner,+r => S.bind(cursor,+j => M.loop0_0(rest,r,S.word(x),j,D.tick(i),S.word(n))))

def branch(+rest: Nat, +xs: Rows(), +x: Nat, +w: Nat, +i: Nat, +n: Nat, +v: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(x)),
    kept(rest,x,i,n,saved(xs,w,v),D.tick(w)),
    M.loop0_0(rest,rec(xs),S.word(x),S.word(w),D.tick(i),S.word(n)))

def rolling(+rest: Nat, +xs: Rows(), x: Nat, w: Nat, +i: Nat, n: Nat) -> S.Value:
  branch(rest,xs,x,w,i,n,read(xs,i))

def access(+xs: Rows(), +i: Nat, +n: Nat, same: {n == S.rows(xs) : Nat}, here: Z.Below(i,n)) ->
  {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}:
  %same : {Nat.is_lt(i,_) == True{} : Bool}
  R.smaller(i,n,here)

def store(+xs: Rows(), +w: Nat, +v: Nat, hit: {Nat.is_lt(w,S.rows(xs)) == True{} : Bool}) ->
  {saved(xs,w,S.word(v)) == rec(S.replaced(xs,w,0n,v)) : S.Value}:
  +ys = S.replaced(xs,w,0n,v)
  %Edit.checked(xs,w,0n,v) : {S.update(_,rec(xs),116n) == rec(ys) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(w,S.rows(xs)),True{},hit) :
    {S.update(S.within(_,S.table(ys)),rec(xs),116n) == rec(ys) : S.Value}
  {==}

# Re-apply the updated field and, only if the write cursor fell
# behind the read cursor, trim the array. This is the continuation
# of the loop, with its input pair abstracted out.
def done(+owner: S.Value, +size: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(S.member(owner,116n)),size),
    S.chain(S.update(S.apply(~S.fit,S.member(owner,116n),
      S.apply(~S.pair,size,Push.cons(S.boundary(False{},64n),Push.empty()))),owner,116n),+v => v),
    owner)

def finish(owner: S.Value, loop: S.Value) -> S.Value:
  S.bind(S.bind(loop,+pair => S.bind(S.first(pair),+record =>
    S.bind(S.second(pair),+size => S.apply(~S.pair,S.member(record,116n),size)))),
    +pair => S.bind(S.update(S.first(pair),owner,116n),+record =>
      S.bind(S.second(pair),+size => done(record,size))))

def ordered(c: Cmp, le: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Empty.absurd({True{} == False{} : Bool},E.conflict(le))

def trim(+xs: Rows(), +w: Nat, +small: {Z.high(32n,w) == False{} : Bool}, held: Z.Below(w,1n+S.rows(xs))) ->
  {S.fit_rows(xs,w,[S.Ones{64n}]) == S.table(S.kept_rows(w,xs)) : S.Value}:
  +n = S.rows(xs)
  +fit = B.low(32n,w)
  +out = S.table(S.kept_rows(w,xs))
  +test = S.choose(S.bit(Nat.is_gt(fit,n)),S.longer_rows(xs,S.shortfall(n,fit),[S.Ones{64n}]),S.table(S.kept_rows(fit,xs)))
  %Equal.sym(Bool,Z.high(63n,w),False{},E.above(31n,32n,w,small)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,w)),test)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,w),False{},small) : {S.within(Bool.not(_),test) == out : S.Value}
  %Equal.sym(Nat,fit,w,E.bits(32n,w,small)) :
    {S.choose(S.bit(Nat.is_gt(_,n)),S.longer_rows(xs,S.shortfall(n,_),[S.Ones{64n}]),S.table(S.kept_rows(_,xs))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_gt(w,n),False{},ordered(Nat.cmp(w,n),T.le(w,n,held))) :
    {S.choose(S.bit(_),S.longer_rows(xs,S.shortfall(n,w),[S.Ones{64n}]),out) == out : S.Value}
  {==}

def shrink(+xs: Rows(), +w: Nat, +bound: {Z.high(32n,S.rows(xs)) == False{} : Bool},
           +held: {Nat.is_lt(w,1n+S.rows(xs)) == True{} : Bool}, yes: Bool) ->
  {S.choose(S.bit(yes),S.chain(S.update(S.fit_rows(xs,w,[S.Ones{64n}]),rec(xs),116n),+v => v),rec(xs)) ==
    rec(Bool.pick(Rows(),yes,S.kept_rows(w,xs),xs)) : S.Value}:
  match yes:
    case False{}: {==}
    case True{}:
      %Equal.sym(S.Value,S.fit_rows(xs,w,[S.Ones{64n}]),S.table(S.kept_rows(w,xs)),
        trim(xs,w,D.shorter(32n,w,S.rows(xs),D.lt(w,1n+S.rows(xs),held),bound),D.lt(w,1n+S.rows(xs),held))) :
        {S.chain(S.update(_,rec(xs),116n),+v => v) == rec(S.kept_rows(w,xs)) : S.Value}
      {==}

def stop(+before: Rows(), +xs: Rows(), +x: Nat, +i: Nat, +w: Nat, +n: Nat,
         +small: {Z.high(32n,n) == False{} : Bool}, +same: {n == S.rows(xs) : Nat},
         +at: {i == n : Nat}, held: Z.Below(w,1n+i)) ->
  {finish(rec(before),M.loop0_0(1n,rec(xs),S.word(x),S.word(w),S.word(i),S.word(n))) ==
   rec(L.compact(0n,xs,x,i,w)) : S.Value}:
  %at : {finish(rec(before),M.loop0_0(1n,rec(xs),S.word(x),S.word(w),S.word(i),S.word(_))) ==
          rec(L.compact(0n,xs,x,i,w)) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,i)),False{},same_order(Z.high(63n,i),i)) :
    {finish(rec(before),S.choose(S.bit(_),rolling(0n,xs,x,w,i,i),S.apply(~S.pair,rec(xs),S.word(w)))) ==
     rec(L.compact(0n,xs,x,i,w)) : S.Value}
  shrink(xs,w,%same : {Z.high(32n,_) == False{} : Bool} small,
    %same : {Nat.is_lt(w,1n+_) == True{} : Bool} %at : {Nat.is_lt(w,1n+_) == True{} : Bool} R.smaller(w,1n+i,held),Cmp.is_gt(Z.compare(S.rows(xs),w)))

# Each step either skips the current row or writes at an index no
# greater than the read index. Both alternatives read again one row later.
def round(+r: Nat, xs: Rows(), x: Nat, j: Nat, next: S.Value, n: Nat) -> S.Value:
  M.loop0_0(1n+r,rec(xs),S.word(x),S.word(j),next,S.word(n))

def pick(+base: Rows(), +fuel: Nat, +xs: Rows(), +x: Nat, +w: Nat, +i: Nat, +n: Nat,
         +v: Nat, keep: Bool, +here: {Nat.is_lt(w,S.rows(xs)) == True{} : Bool},
         +step: {D.tick(i) == S.word(1n+i) : S.Value}, +move: {D.tick(w) == S.word(1n+w) : S.Value},
         +yes: Rows(), +no: Rows(),
         take: {finish(rec(base),M.loop0_0(fuel,rec(S.replaced(xs,w,0n,v)),S.word(x),S.word(1n+w),S.word(1n+i),S.word(n))) == rec(yes) : S.Value},
         skip: {finish(rec(base),M.loop0_0(fuel,rec(xs),S.word(x),S.word(w),S.word(1n+i),S.word(n))) == rec(no) : S.Value}) ->
  {finish(rec(base),S.choose(S.bit(keep),kept(fuel,x,i,n,saved(xs,w,S.word(v)),D.tick(w)),
     M.loop0_0(fuel,rec(xs),S.word(x),S.word(w),D.tick(i),S.word(n)))) ==
   rec(Bool.pick(Rows(),keep,yes,no)) : S.Value}:
  match keep:
    case False{}:
      %Equal.sym(S.Value,D.tick(i),S.word(1n+i),step) :
        {finish(rec(base),M.loop0_0(fuel,rec(xs),S.word(x),S.word(w),_,S.word(n))) == rec(no) : S.Value}
      skip
    case True{}:
      +ys = S.replaced(xs,w,0n,v)
      %Equal.sym(S.Value,saved(xs,w,S.word(v)),rec(ys),store(xs,w,v,here)) :
        {finish(rec(base),kept(fuel,x,i,n,_,D.tick(w))) == rec(yes) : S.Value}
      %Equal.sym(S.Value,D.tick(w),S.word(1n+w),move) :
        {finish(rec(base),kept(fuel,x,i,n,rec(ys),_)) == rec(yes) : S.Value}
      %Equal.sym(S.Value,D.tick(i),S.word(1n+i),step) :
        {finish(rec(base),M.loop0_0(fuel,rec(ys),S.word(x),S.word(1n+w),_,S.word(n))) == rec(yes) : S.Value}
      take

def Current(+base: Rows(), +fuel: Nat, +rest: Nat, +xs: Rows(), +x: Nat, +w: Nat, +i: Nat, +n: Nat) -> Data:
  {finish(rec(base),M.loop0_0(fuel,rec(xs),S.word(x),S.word(w),S.word(i),S.word(n))) ==
    rec(L.compact(rest,xs,x,i,w)) : S.Value}

def step(+base: Rows(), +rest: Nat, +fuel: Nat, +xs: Rows(), +x: Nat, +w: Nat, +i: Nat, +n: Nat,
         +small: {Z.high(63n,n) == False{} : Bool}, +same: {n == S.rows(xs) : Nat},
         +here: {Nat.is_lt(i,n) == True{} : Bool}, +ready: {Nat.is_lt(w,n) == True{} : Bool},
         take: Current(base,fuel,rest,S.replaced(xs,w,0n,L.cell(xs,i)),x,1n+w,1n+i,n),
         skip: Current(base,fuel,rest,xs,x,w,1n+i,n)) -> Current(base,1n+fuel,1n+rest,xs,x,w,i,n):
  +v = L.cell(xs,i)
  +out = rec(L.compact(1n+rest,xs,x,i,w))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,n)),True{},D.first(i,n,small,here)) :
    {finish(rec(base),S.choose(S.bit(_),rolling(fuel,xs,x,w,i,n),S.apply(~S.pair,rec(xs),S.word(w)))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},access(xs,i,n,same,D.lt(i,n,here))) :
    {finish(rec(base),branch(fuel,xs,x,w,i,n,S.within(_,S.word(v)))) == out : S.Value}
  pick(base,fuel,xs,x,w,i,n,v,Nat.is_ne(v,x),access(xs,w,n,same,D.lt(w,n,ready)),
    D.increment(63n,i,n,D.lt(i,n,here),small),D.increment(63n,w,n,D.lt(w,n,ready),small),
    L.compact(rest,S.replaced(xs,w,0n,v),x,1n+i,1n+w),L.compact(rest,xs,x,1n+i,w),take,skip)

# The number of unread rows plus the read cursor is the original
# length. Every store preserves this length and keeps write <= read.
def scan(+base: Rows(), rest: Nat, +xs: Rows(), +x: Nat, +w: Nat, +i: Nat, +n: Nat,
         +small: {Z.high(32n,n) == False{} : Bool}, +same: {n == S.rows(xs) : Nat},
         +left: {Nat.add(i,rest) == n : Nat}, +held: {Nat.is_lt(w,1n+i) == True{} : Bool}) ->
  Current(base,1n+rest,rest,xs,x,w,i,n):
  match rest:
    case 0n:
      stop(base,xs,x,i,w,n,small,same,%A.right_zero(i) : {_ == n : Nat} left,D.lt(w,1n+i,held))
    case 1n++tail:
      +v = L.cell(xs,i)
      +here = R.smaller(i,n,end(i,tail,n,left))
      +in_range = R.smaller(w,n,T.grow(w,1n+i,n,D.lt(w,1n+i,held),D.lt(i,n,here)))
      +remaining = inc(i,tail,n,left)
      step(base,tail,1n+tail,xs,x,w,i,n,E.above(31n,32n,n,small),same,here,in_range,
        scan(base,tail,S.replaced(xs,w,0n,v),x,1n+w,1n+i,n,small,Edit.still(xs,w,0n,v,n,same),remaining,held),
        scan(base,tail,xs,x,w,1n+i,n,small,same,remaining,
          R.smaller(w,2n+i,A.weaken(w,1n+i,D.lt(w,1n+i,held)))))

def start(+xs: Rows(), +x: Nat, negative: Bool, empty: Bool,
          ok: {S.choose(S.bit(negative),S.bit(True{}),S.bit(Bool.not(Z.high(32n,S.rows(xs))))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(empty)),rec(xs),
     finish(rec(xs),round(S.rows(xs),xs,x,0n,S.word(0n),S.rows(xs)))) ==
   rec(Bool.pick(Rows(),negative,xs,Bool.pick(Rows(),empty,xs,L.compact(S.rows(xs),xs,x,0n,0n)))) : S.Value}:
  match negative empty:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      scan(xs,S.rows(xs),xs,x,0n,0n,S.rows(xs),D.fits(Z.high(32n,S.rows(xs)),ok),{==},{==},{==})

def translation(+xs: Rows(), +node: Nat) ->
  {M.run(xs,node) == G.eval(C.tree(),C.inputs(xs,node),S.Exact{}) : S.Value}:
  Agreement.translation(xs,node)

def L.compacted(xs,node,ok):
  +x = S.bits64(node)
  start(xs,x,Cmp.is_lt(Z.compare(x,0n)),Nat.is_eq(S.rows(xs),0n),ok)

def Safety.total(xs,node,ok):
  +xs = xs
  +node = node
  (L.output(xs,S.bits64(node)),L.compacted(xs,node,ok))

def Safety.satisfiable():
  ([[3n],[4n],[3n]],(3n,{==}))
