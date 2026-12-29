import Base
import ./BitmapMath.bend as Step
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Enlarge.bend as E
import ./Links.bend as L
import ./ListLinks.bend as Edit
import ./MemoRows.bend as Memo
import ./Model.bend as M
import ./RehashBounds.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as T
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as W

def Rows() -> Data: List<&2,List<&2,Nat>>

def fetch(xs: Rows(), i: Nat, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(k)))

def wide(xs: Rows(), i: Nat, k: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(xs,i),k))

def load(+xs: Rows(), +i: Nat, +k: Nat, inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {fetch(xs,i,k) == S.word(S.cell(S.row_at(xs,i),k)) : S.Value}:
  +cell = S.word(S.cell(S.row_at(xs,i),k))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,cell) == cell : S.Value}
  {==}

def cast(+i: Nat, +small: {Z.high(31n,i) == False{} : Bool}) ->
  {S.cast32(S.Exact{},S.word(i)) == S.word(i) : S.Value}:
  +v = B.low(32n,i)
  %Equal.sym(Bool,Z.high(31n,i),False{},small) :
    {S.within(Bool.or(Bool.not(_),Nat.is_eq(B.extend(31n,32n,v),i)),S.word(v)) == S.word(i) : S.Value}
  %Equal.sym(Nat,v,i,E.bits(32n,i,E.next(31n,i,small))) : {S.word(_) == S.word(i) : S.Value}
  {==}

def shape(+x: Nat, +y: Nat, +z: Nat, +c: Nat) ->
  {M.fn252345(S.word(x),S.word(y),S.word(z),S.word(c)) ==
   I.finish(63n,K.shift_xor(64n,29n,I.raw(64n,K.first(),K.second(),K.prime(),x,y,z)),c) : S.Value}:
  {==}

def bucket(+x: Nat, +y: Nat, +z: Nat, +count: Nat, ok: I.Positive(63n,count)) ->
  I.Correct(M.fn252345(S.word(x),S.word(y),S.word(z),S.word(count)),64n,I.triple(64n,K.first(),K.second(),K.prime(),29n,x,y,z),count):
  I.slot(M.fn252345(S.word(x),S.word(y),S.word(z),S.word(count)),
    K.shift_xor(64n,29n,I.raw(64n,K.first(),K.second(),K.prime(),x,y,z)),I.triple(64n,K.first(),K.second(),K.prime(),29n,x,y,z),
    count,shape(x,y,z,count),I.three(64n,K.first(),K.second(),K.prime(),29n,x,y,z),ok)

def field(+xs: Rows(), +i: Nat, +k: Nat, inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.widen32(fetch(xs,i,k)) == S.word(wide(xs,i,k)) : S.Value}:
  %Equal.sym(S.Value,fetch(xs,i,k),S.word(S.cell(S.row_at(xs,i),k)),load(xs,i,k,inside)) :
    {S.widen32(_) == S.word(wide(xs,i,k)) : S.Value}
  {==}

def supplied(+a: S.Value, +b: S.Value, +d: S.Value, +x: Nat, +y: Nat, +z: Nat, +c: Nat, +h: Nat,
             first: {a == S.word(x) : S.Value}, second: {b == S.word(y) : S.Value}, third: {d == S.word(z) : S.Value},
             key: {h == I.triple(64n,K.first(),K.second(),K.prime(),29n,x,y,z) : Nat}, ok: I.Positive(63n,c)) ->
  I.Correct(M.fn252345(a,b,d,S.word(c)),64n,h,c):
  %Equal.sym(S.Value,a,S.word(x),first) : I.Correct(M.fn252345(_,b,d,S.word(c)),64n,h,c)
  %Equal.sym(S.Value,b,S.word(y),second) : I.Correct(M.fn252345(S.word(x),_,d,S.word(c)),64n,h,c)
  %Equal.sym(S.Value,d,S.word(z),third) : I.Correct(M.fn252345(S.word(x),S.word(y),_,S.word(c)),64n,h,c)
  %Equal.sym(Nat,h,I.triple(64n,K.first(),K.second(),K.prime(),29n,x,y,z),key) :
    I.Correct(M.fn252345(S.word(x),S.word(y),S.word(z),S.word(c)),64n,_,c)
  bucket(x,y,z,c,ok)

def slot(+xs: Rows(), +i: Nat, +c: Nat, +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, ok: I.Positive(63n,c)) ->
  I.Correct(M.fn252345(
    S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)),64n,
      I.triple(64n,K.first(),K.second(),K.prime(),29n,wide(xs,i,0n),wide(xs,i,2n),wide(xs,i,1n)),c):
  supplied(S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),
    wide(xs,i,0n),wide(xs,i,2n),wide(xs,i,1n),c,I.triple(64n,K.first(),K.second(),K.prime(),29n,wide(xs,i,0n),wide(xs,i,2n),wide(xs,i,1n)),
    field(xs,i,0n,inside),field(xs,i,2n,inside),field(xs,i,1n,inside),{==},ok)

type Relinked is Data:
  Relinked{reads: List<&2,List<&2,Nat>>, heads: List<&2,List<&2,Nat>>}

def record(xs: Rows(), hs: Rows()) -> S.Value:
  S.put(17n,S.table(xs),S.put(37n,S.table(hs),S.blank()))

def out(p: Relinked) -> S.Value:
  match p:
    case Relinked{xs,hs}: record(xs,hs)

def first(hs: Rows(), j: Nat) -> Nat:
  S.cell(S.row_at(hs,j),0n)

# At row i, put its old bucket head in reads[i].next, then make i the new head.
def Trace(k: Nat, +xs: Rows(), +hs: Rows(), +c: Nat, +i: Nat, result: Relinked) -> Type:
  match k:
    case 0n: {result == Relinked{xs,hs} : Relinked}
    case 1n+d:
      &j:Nat -> {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} & U.Few(i) & {Nat.is_lt(j,c) == True{} : Bool} &
        {M.fn252345(
          S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)) ==
              S.word(j) : S.Value} &
        Trace(d,S.replaced(xs,i,3n,first(hs,j)),S.replaced(hs,j,0n,i),c,1n+i,result)

def Final(k: Nat, xs: Rows(), hs: Rows(), c: Nat, i: Nat, v: S.Value) -> Type:
  &x:Relinked -> {v == out(x) : S.Value} & Trace(k,xs,hs,c,i,x)

def saved(+d: Nat, +xs: Rows(), +hs: Rows(), +c: Nat, +i: Nat, +j: Nat, +v: S.Value,
          inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, small: U.Few(i),
          width: {Nat.is_lt(j,c) == True{} : Bool},
          selected: {M.fn252345(
            S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)) ==
              S.word(j) : S.Value},
          done: Final(d,S.replaced(xs,i,3n,first(hs,j)),S.replaced(hs,j,0n,i),c,1n+i,v)) ->
  Final(1n+d,xs,hs,c,i,v):
  (x,same,follow) = done
  (x,same,j,inside,small,width,selected,follow)

def Above(c: Nat) -> Data:
  {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}

def scan(k: Nat, v: S.Value, old: S.Value, +c: Nat, i: S.Value, n: Nat) -> S.Value:
  M.loop0_1(k,v,old,S.word(c),S.word(c),i,S.word(n))

def change(xs: S.Value, i: S.Value, col: Nat, x: S.Value) -> S.Value:
  S.apply(~S.revise,xs,S.apply(~S.pair,i,S.apply(~S.pair,S.word(col),x)))

def bumped(i: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))

def after(k: Nat, +v: S.Value, old: S.Value, c: Nat, +i: Nat, n: Nat, j: S.Value) -> S.Value:
  S.chain(S.update(change(S.member(v,37n),j,0n,S.cast32(S.Exact{},S.word(i))),v,37n),
    +next => scan(k,next,old,c,bumped(i),n))

def before(k: Nat, +v: S.Value, old: S.Value, c: Nat, +i: Nat, n: Nat, +j: S.Value) -> S.Value:
  +prior = S.apply(~S.column,S.member(v,37n),S.apply(~S.pair,j,S.word(0n)))
  S.chain(S.update(change(S.member(v,17n),S.word(i),3n,prior),v,17n),
    +next => after(k,next,old,c,i,n,j))

def row(+xs: Rows(), +i: Nat) -> S.Value:
  S.bind(S.word(i), +at => S.second(S.apply(~S.pair, S.apply(~S.index,S.table(xs),at),at)))

def body(k: Nat, +v: S.Value, old: S.Value, +c: Nat, i: Nat, n: Nat, +at: S.Value) -> S.Value:
  S.bind(at,+index =>
    S.bind(M.fn252345(
      S.widen32(S.apply(~S.column,S.member(v,17n),S.apply(~S.pair,index,S.word(0n)))),
      S.widen32(S.apply(~S.column,S.member(v,17n),S.apply(~S.pair,index,S.word(2n)))),
      S.widen32(S.apply(~S.column,S.member(v,17n),S.apply(~S.pair,index,S.word(1n)))),S.word(c)),
      +j => before(k,v,old,c,i,n,j)))

def found(+xs: Rows(), +i: Nat, ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {row(xs,i) == S.word(i) : S.Value}:
  +item : S.Value = S.Good{S.Row{S.row_at(xs,i)}}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) :
    {S.second(S.apply(~S.pair,S.within(_,item),S.word(i))) == S.word(i) : S.Value}
  {==}

def pushed(+k: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat, +j: Nat,
           +small: U.Few(i), free: {Nat.is_lt(j,S.rows(hs)) == True{} : Bool}) ->
  {after(k,record(xs,hs),old,c,i,n,S.word(j)) == scan(k,record(xs,S.replaced(hs,j,0n,i)),old,c,S.word(1n+i),n) : S.Value}:
  +v = record(xs,hs)
  +dest = S.replaced(hs,j,0n,i)
  +end = scan(k,record(xs,dest),old,c,S.word(1n+i),n)
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(i)),S.word(i),cast(i,small)) :
    {S.chain(S.update(change(S.table(hs),S.word(j),0n,_),v,37n),+next => scan(k,next,old,c,bumped(i),n)) == end : S.Value}
  %Equal.sym(S.Value,S.set_row(hs,j,0n,i),S.table(dest),Edit.allowed(hs,j,0n,i,free)) :
    {S.chain(S.update(_,v,37n),+next => scan(k,next,old,c,bumped(i),n)) == end : S.Value}
  %Equal.sym(S.Value,bumped(i),S.word(1n+i),Step.increment(i,E.below(32n,i,E.next(31n,i,small)))) :
    {scan(k,record(xs,dest),old,c,_,n) == end : S.Value}
  {==}

def joined(+k: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat, +j: Nat,
           small: U.Few(i), inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, +free: {Nat.is_lt(j,S.rows(hs)) == True{} : Bool}) ->
  {before(k,record(xs,hs),old,c,i,n,S.word(j)) ==
    scan(k,record(S.replaced(xs,i,3n,first(hs,j)),S.replaced(hs,j,0n,i)),old,c,S.word(1n+i),n) : S.Value}:
  +v = record(xs,hs)
  +dest = S.replaced(xs,i,3n,first(hs,j))
  +end = scan(k,record(dest,S.replaced(hs,j,0n,i)),old,c,S.word(1n+i),n)
  %Equal.sym(S.Value,fetch(hs,j,0n),S.word(first(hs,j)),load(hs,j,0n,free)) :
    {S.chain(S.update(change(S.table(xs),S.word(i),3n,_),v,17n),+next => after(k,next,old,c,i,n,S.word(j))) == end : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,3n,first(hs,j)),S.table(dest),Edit.allowed(xs,i,3n,first(hs,j),inside)) :
    {S.chain(S.update(_,v,17n),+next => after(k,next,old,c,i,n,S.word(j))) == end : S.Value}
  pushed(k,dest,hs,old,c,i,n,j,small,free)

def advanced(+k: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat,
             +small: U.Few(i), +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, count: {S.rows(hs) == c : Nat},
             +j: Nat, computed: {M.fn252345(
               S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)) ==
              S.word(j) : S.Value},
             limit: {Nat.is_lt(j,c) == True{} : Bool}) ->
  {body(k,record(xs,hs),old,c,i,n,row(xs,i)) ==
    scan(k,record(S.replaced(xs,i,3n,first(hs,j)),S.replaced(hs,j,0n,i)),old,c,S.word(1n+i),n) : S.Value}:
  +v = record(xs,hs)
  +end = scan(k,record(S.replaced(xs,i,3n,first(hs,j)),S.replaced(hs,j,0n,i)),old,c,S.word(1n+i),n)
  +free : {Nat.is_lt(j,S.rows(hs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(hs),c,count) : {Nat.is_lt(j,_) == True{} : Bool}
    limit
  %Equal.sym(S.Value,row(xs,i),S.word(i),found(xs,i,inside)) :
    {body(k,v,old,c,i,n,_) == end : S.Value}
  %Equal.sym(S.Value,M.fn252345(
    S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)),S.word(j),computed) :
    {S.bind(_,+index => before(k,v,old,c,i,n,index)) == end : S.Value}
  joined(k,xs,hs,old,c,i,n,j,small,inside,free)

def test(+k: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat,
         isSmall: U.Few(i), limit: U.Few(n), +b: Bool, cond: {Nat.is_lt(i,n) == b : Bool}) ->
  {scan(1n+k,record(xs,hs),old,c,S.word(i),n) ==
   S.choose(S.bit(b),body(k,record(xs,hs),old,c,i,n,row(xs,i)),record(xs,hs)) : S.Value}:
  +v = record(xs,hs)
  +next = body(k,v,old,c,i,n,row(xs,i))
  +goal = S.choose(S.bit(b),next,v)
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),W.unsigned(i,n,E.above(32n,31n,i,isSmall),E.above(32n,31n,n,limit))) :
    {S.choose(S.bit(Cmp.is_lt(_)),next,v) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,n),b,cond) : {S.choose(S.bit(_),next,v) == goal : S.Value}
  {==}

def following(+xs: Rows(), +i: Nat, +col: Nat, +value: Nat, +n: Nat, current: {S.rows(xs) == n : Nat}) ->
  {S.rows(S.replaced(xs,i,col,value)) == n : Nat}:
  %current : {S.rows(S.replaced(xs,i,col,value)) == _ : Nat}
  Memo.length(xs,i,col,value)

def finished(+xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +n: Nat, +limit: U.Few(n)) ->
  {scan(1n,record(xs,hs),old,c,S.word(n),n) == record(xs,hs) : S.Value}:
  test(0n,xs,hs,old,c,n,n,limit,limit,False{},
    %Equal.sym(Cmp,Nat.cmp(n,n),EQ{},T.equal(n)) : {Cmp.is_lt(_) == False{} : Bool} {==})

def More(+d: Nat, +old: S.Value, +c: Nat, +i: Nat, +n: Nat) -> Type:
  @+ys:Rows() -> @+ts:Rows() -> {S.rows(ys) == n : Nat} -> {S.rows(ts) == c : Nat} -> {Nat.add(d,1n+i) == n : Nat} ->
    Final(d,ys,ts,c,1n+i,scan(1n+d,record(ys,ts),old,c,S.word(1n+i),n))

def iteration(+d: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat, +limit: U.Few(n),
              +reads: {S.rows(xs) == n : Nat}, +heads: {S.rows(hs) == c : Nat}, +later: {Nat.add(d,1n+i) == n : Nat},
              +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, +below: {Nat.is_lt(i,n) == True{} : Bool},
              +h: Nat, result: I.Correct(M.fn252345(
                S.widen32(fetch(xs,i,0n)),S.widen32(fetch(xs,i,2n)),S.widen32(fetch(xs,i,1n)),S.word(c)),64n,h,c),
              rest: More(d,old,c,i,n)) ->
  Final(1n+d,xs,hs,c,i,scan(2n+d,record(xs,hs),old,c,S.word(i),n)):
  (computed,bound) = result
  +computed = computed
  +j = K.select(64n,h,I.previous(c))
  +width = L.smaller(j,c,bound)
  +v = record(xs,hs)
  +prior = first(hs,j)
  +ys = S.replaced(xs,i,3n,prior)
  +ts = S.replaced(hs,j,0n,i)
  +small = R.shrunk(31n,i,n,below,limit)
  +next = body(1n+d,v,old,c,i,n,row(xs,i))
  +call = scan(1n+d,record(ys,ts),old,c,S.word(1n+i),n)
  %Equal.sym(S.Value,scan(2n+d,v,old,c,S.word(i),n),next,test(1n+d,xs,hs,old,c,i,n,small,limit,True{},below)) :
    Final(1n+d,xs,hs,c,i,_)
  %Equal.sym(S.Value,next,call,advanced(1n+d,xs,hs,old,c,i,n,small,inside,heads,j,computed,width)) :
    Final(1n+d,xs,hs,c,i,_)
  saved(d,xs,hs,c,i,j,call,inside,small,width,computed,
    rest(ys,ts,following(xs,i,3n,prior,n,reads),following(hs,j,0n,i,c,heads),later))

def loaded(k: Nat, +xs: Rows(), +hs: Rows(), +old: S.Value, +c: Nat, +i: Nat, +n: Nat, +limit: U.Few(n), +ok: Above(c),
           +reads: {S.rows(xs) == n : Nat}, +heads: {S.rows(hs) == c : Nat}, +remaining: {Nat.add(k,i) == n : Nat}) ->
  Final(k,xs,hs,c,i,scan(1n+k,record(xs,hs),old,c,S.word(i),n)):
  match k:
    case 0n:
      (Relinked{xs,hs},
       %Equal.sym(Nat,i,n,remaining) : {scan(1n,record(xs,hs),old,c,S.word(_),n) == record(xs,hs) : S.Value}
       finished(xs,hs,old,c,n,limit),{==})
    case 1n+ +d:
      +later : {Nat.add(d,1n+i) == n : Nat} =
        %remaining : {Nat.add(d,1n+i) == _ : Nat}
        A.right_succ(d,i)
      +below : {Nat.is_lt(i,n) == True{} : Bool} =
        %later : {Nat.is_lt(i,_) == True{} : Bool}
        R.later_by(d,i)
      +inside : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(xs),n,reads) : {Nat.is_lt(i,_) == True{} : Bool}
        below
      iteration(d,xs,hs,old,c,i,n,limit,reads,heads,later,inside,below,
        I.triple(64n,K.first(),K.second(),K.prime(),29n,wide(xs,i,0n),wide(xs,i,2n),wide(xs,i,1n)),slot(xs,i,c,inside,ok),
        +ys => +ts => a => b => later => loaded(d,ys,ts,old,c,1n+i,n,limit,ok,a,b,later))
