import Base
import ./LoopAgreement.bend as Agreement
import ./Bounds.bend as A
import ./Capture.bend as C
import ./ConstantWrap.bend as X
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./NodeLinks.bend as N
import ./Positive.bend as P
import ./ProbeTable.bend as Probe
import ./SignedOrder.bend as O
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

def cell(+xs: Rows(), +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(L.cell(xs,i)))

def before(v: S.Value, x: Nat) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},v,S.word(x))

def search(fuel: Nat, +xs: Rows(), start: S.Value, x: Nat, i: S.Value) -> S.Value:
  M.loop0_0(fuel,rec(xs),start,S.word(x),i,S.word(S.rows(xs)))

def go(fuel: Nat, xs: Rows(), start: S.Value, x: Nat, i: S.Value) -> S.Value:
  S.bind(i,+j => search(fuel,xs,start,x,j))

# A search can return the end index, but never a larger one.
def Found(value: S.Value, +at: Nat, n: Nat) -> Type:
  {value == S.word(at) : S.Value} & {Nat.is_lt(at,1n+n) == True{} : Bool}

def next(+fuel: Nat, +xs: Rows(), +start: S.Value, +x: Nat, +i: Nat, advance: Bool,
         +after: Nat, +ok: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool},
         +move: {D.tick(i) == S.word(1n+i) : S.Value},
         later: Found(search(fuel,xs,start,x,S.word(1n+i)),after,S.rows(xs))) ->
  Found(S.choose(S.bit(advance),go(fuel,xs,start,x,D.tick(i)),S.word(i)),
        Bool.pick(Nat,advance,after,i),S.rows(xs)):
  match advance:
    case False{}: ({==},ok)
    case True{}:
      %Equal.sym(S.Value,D.tick(i),S.word(1n+i),move) : Found(go(fuel,xs,start,x,_),after,S.rows(xs))
      later

def exhausted(+i: Nat, +n: Nat, ok: {Nat.is_le(n,Nat.add(i,0n)) == True{} : Bool}) ->
  {Nat.is_lt(i,n) == False{} : Bool}:
  D.low(Nat.is_lt(i,n),
    %E.reversed(n,i) : {_ == True{} : Bool}
    %A.right_zero(i) : {Nat.is_le(n,_) == True{} : Bool}
    ok)

def move(+i: Nat, +t: Nat, +n: Nat, left: {Nat.is_le(n,Nat.add(i,1n+t)) == True{} : Bool}) ->
  {Nat.is_le(n,Nat.add(1n+i,t)) == True{} : Bool}:
  %A.right_succ(i,t) : {Nat.is_le(n,_) == True{} : Bool}
  left

def guard(+xs: Rows(), +i: Nat, v: Nat, +inside: Bool) -> S.Value:
  S.choose(S.bit(inside),before(S.within(inside,S.word(L.cell(xs,i))),v),S.bit(False{}))

def stopped(+xs: Rows(), +start: S.Value, +v: Nat, +i: Nat,
            +small: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +ok: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool},
            +last: {Nat.is_lt(i,S.rows(xs)) == False{} : Bool}) ->
  Found(search(1n,xs,start,v,S.word(i)),i,S.rows(xs)):
  +n = S.rows(xs)
  +move = go(0n,xs,start,v,D.tick(i))
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),D.signed(i,n,small,D.lt(i,1n+n,ok))) :
    Found(S.choose(S.choose(S.bit(Cmp.is_lt(_)),before(cell(xs,i),v),S.bit(False{})),move,S.word(i)),i,n)
  %Equal.sym(Bool,Nat.is_lt(i,n),False{},last) :
    Found(S.choose(guard(xs,i,v,_),move,S.word(i)),i,n)
  ({==},ok)

def query(+xs: Rows(), +start: S.Value, +v: Nat, +i: Nat, +fuel: Nat, +rest: Nat,
          +small: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +ok: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool},
          inside: Bool, +known: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
          later: @yes:{Nat.is_lt(i,S.rows(xs)) == True{} : Bool} ->
            Found(search(fuel,xs,start,v,S.word(1n+i)),L.find(rest,xs,1n+i,v),S.rows(xs))) ->
  Found(S.choose(guard(xs,i,v,inside),go(fuel,xs,start,v,D.tick(i)),S.word(i)),
    Bool.pick(Nat,inside,Bool.pick(Nat,Cmp.is_lt(Z.compare(L.cell(xs,i),v)),L.find(rest,xs,1n+i,v),i),i),S.rows(xs)):
  match inside:
    case False{}: ({==},ok)
    case True{}:
      next(fuel,xs,start,v,i,Cmp.is_lt(Z.compare(L.cell(xs,i),v)),L.find(rest,xs,1n+i,v),ok,
        D.increment(63n,i,S.rows(xs),D.lt(i,S.rows(xs),known),small),later(known))

# Counting only the unread suffix is unnecessary. The original length
# provides enough rounds even when the caller skips the first rows.
def find(rest: Nat, +xs: Rows(), +start: S.Value, +v: Nat, +i: Nat,
         +small: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +ok: {Nat.is_lt(i,1n+S.rows(xs)) == True{} : Bool},
         +left: {Nat.is_le(S.rows(xs),Nat.add(i,rest)) == True{} : Bool}) ->
  Found(search(1n+rest,xs,start,v,S.word(i)),L.find(rest,xs,i,v),S.rows(xs)):
  match rest:
    case 0n:
      stopped(xs,start,v,i,small,ok,exhausted(i,S.rows(xs),left))
    case 1n++tail:
      +n = S.rows(xs)
      +at = L.find(1n+tail,xs,i,v)
      %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),D.signed(i,n,small,D.lt(i,1n+n,ok))) :
        Found(S.choose(S.choose(S.bit(Cmp.is_lt(_)),before(cell(xs,i),v),S.bit(False{})),
          go(1n+tail,xs,start,v,D.tick(i)),S.word(i)),at,n)
      query(xs,start,v,i,1n+tail,tail,small,ok,Nat.is_lt(i,n),{==},
        here => find(tail,xs,start,v,1n+i,small,here,move(i,tail,n,left)))

# Work back from the new last row. At each step the source and
# destination are valid, and the previous index is an exact subtraction.
def prev(+i: Nat, +n: Nat, ok: {Nat.is_lt(1n+i,n) == True{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  R.smaller(i,n,T.grow(i,1n+i,n,D.lt(i,1n+i,E.last(i)),A.weaken(1n+i,n,D.lt(1n+i,n,ok))))

def none(i: Nat) -> {Nat.is_lt(i,0n) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: {==}

def limit(i: Nat, j: Nat, near: {Nat.is_lt(i,1n+j) == True{} : Bool},
          last: {Nat.is_lt(i,j) == False{} : Bool}) -> {i == j : Nat}:
  match i j:
    case 0n 0n: {==}
    case 1n+y 0n: Empty.absurd({1n+y == 0n : Nat},E.conflict(%none(y) : {_ == True{} : Bool} near))
    case 0n 1n+y:
      Empty.absurd({0n == 1n+y : Nat},E.conflict(Equal.sym(Bool,True{},False{},last)))
    case 1n+a 1n+b:
      %limit(a,b,near,last) : {1n+a == 1n+_ : Nat}
      {==}

def ordered(+i: Nat, +j: Nat, left: {Z.high(63n,i) == False{} : Bool},
            right: {Z.high(63n,j) == False{} : Bool}) -> {Cmp.is_gt(Z.compare(i,j)) == Nat.is_lt(j,i) : Bool}:
  %Equal.sym(Bool,Z.high(63n,i),False{},left) :
    {Cmp.is_gt(Z.order(_,Z.high(63n,j),i,j)) == Nat.is_lt(j,i) : Bool}
  %Equal.sym(Bool,Z.high(63n,j),False{},right) :
    {Cmp.is_gt(Z.order(False{},_,i,j)) == Nat.is_lt(j,i) : Bool}
  E.flipped(j,i)

def put(+xs: Rows(), +i: Nat, value: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),value))),rec(xs),174n)

def store(+xs: Rows(), +i: Nat, +v: Nat, hit: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {put(xs,i,S.word(v)) == rec(S.replaced(xs,i,0n,v)) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Edit.checked(xs,i,0n,v) : {S.update(_,rec(xs),174n) == rec(ys) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},hit) :
    {S.update(S.within(_,S.table(ys)),rec(xs),174n) == rec(ys) : S.Value}
  {==}

def copy(+xs: Rows(), pos: Nat, idx: S.Value) -> S.Value:
  put(xs,pos,S.apply(~S.column,S.table(xs),S.apply(~S.pair,idx,S.word(0n))))

def slide(fuel: Nat, xs: Rows(), +at: Nat, start: Nat, v: Nat, n: Nat, j: S.Value) -> S.Value:
  M.loop0_1(fuel,rec(xs),S.word(start),S.word(v),S.word(at),S.word(n),S.word(at),j)

def result(xs: Rows(), at: Nat) -> S.Value:
  S.Good{S.Pair{L.record(xs),S.Word{at}}}

def Moved(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +j: Nat) -> Data:
  {slide(fuel,xs,at,start,v,n,S.word(j)) == result(L.shift(j,xs,at),at) : S.Value}

def resume(fuel: Nat, data: S.Value, +at: Nat, start: Nat, v: Nat, n: Nat, pos: S.Value) -> S.Value:
  S.chain(data,+owner => S.bind(pos,+k =>
    M.loop0_1(fuel,owner,S.word(start),S.word(v),S.word(at),S.word(n),S.word(at),k)))

def resume_ok(+fuel: Nat, +ys: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +j: Nat,
              +data: S.Value, +pos: S.Value, +out: S.Value, wrote: {data == rec(ys) : S.Value},
              moved: {pos == S.word(j) : S.Value}, later: {slide(fuel,ys,at,start,v,n,S.word(j)) == out : S.Value}) ->
  {resume(fuel,data,at,start,v,n,pos) == out : S.Value}:
  %Equal.sym(S.Value,data,rec(ys),wrote) :
    {resume(fuel,_,at,start,v,n,pos) == out : S.Value}
  %Equal.sym(S.Value,pos,S.word(j),moved) :
    {resume(fuel,rec(ys),at,start,v,n,_) == out : S.Value}
  later

def retreat(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +j: Nat,
            +pos: S.Value, +moved: {pos == S.word(j) : S.Value},
            +here: {Nat.is_lt(1n+j,S.rows(xs)) == True{} : Bool},
            later: Moved(fuel,S.replaced(xs,1n+j,0n,L.cell(xs,j)),at,start,v,n,j)) ->
  {resume(fuel,copy(xs,1n+j,pos),at,start,v,n,pos) == result(L.shift(j,S.replaced(xs,1n+j,0n,L.cell(xs,j)),at),at) : S.Value}:
  +ys = S.replaced(xs,1n+j,0n,L.cell(xs,j))
  +out = result(L.shift(j,ys,at),at)
  wrote : {copy(xs,1n+j,pos) == rec(ys) : S.Value} =
    %Equal.sym(S.Value,pos,S.word(j),moved) :
      {copy(xs,1n+j,_) == rec(ys) : S.Value}
    %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},prev(j,S.rows(xs),here)) :
      {put(xs,1n+j,S.within(_,S.word(L.cell(xs,j)))) == rec(ys) : S.Value}
    store(xs,1n+j,L.cell(xs,j),here)
  resume_ok(fuel,ys,at,start,v,n,j,copy(xs,1n+j,pos),pos,out,wrote,moved,later)

def turn(+xs: Rows(), +at: Nat, +j: Nat, +yes: S.Value, +ys: Rows(),
         +near: {Nat.is_lt(at,2n+j) == True{} : Bool}, go: Bool, +test: {Nat.is_lt(at,1n+j) == go : Bool},
         later: @earlier:{Nat.is_lt(at,1n+j) == True{} : Bool} -> {yes == result(ys,at) : S.Value}) ->
  {S.choose(S.bit(go),yes,result(xs,1n+j)) ==
    result(Bool.pick(Rows(),go,ys,xs),at) : S.Value}:
  match go:
    case True{}: later(test)
    case False{}:
      %Equal.sym(Nat,at,1n+j,limit(at,1n+j,near,test)) : {result(xs,1n+j) == result(xs,_) : S.Value}
      {==}

def slide_zero(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, only: {Nat.is_lt(at,1n) == True{} : Bool}) ->
  Moved(2n,xs,at,start,v,n,0n):
  %Equal.sym(Nat,at,0n,limit(at,0n,only,none(at))) : Moved(2n,xs,_,start,v,n,0n)
  {==}

def step(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +i: Nat) ->
  {slide(1n+fuel,xs,at,start,v,n,S.word(i)) ==
    S.choose(S.bit(Cmp.is_gt(Z.compare(i,at))),
      resume(fuel,copy(xs,i,X.minus(S.word(i),S.Exact{})),at,start,v,n,X.minus(S.word(i),S.Exact{})),
      result(xs,i)) : S.Value}:
  {==}

def route(+xs: Rows(), +at: Nat, +j: Nat, +more: S.Value, +data: Rows(),
          +low: {Z.high(63n,at) == False{} : Bool}, +below: {Z.high(63n,1n+j) == False{} : Bool},
          +near: {Nat.is_lt(at,2n+j) == True{} : Bool},
          later: @earlier:{Nat.is_lt(at,1n+j) == True{} : Bool} -> {more == result(data,at) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_gt(Z.compare(1n+j,at))),more,result(xs,1n+j)) ==
    result(Bool.pick(Rows(),Nat.is_gt(1n+j,at),data,xs),at) : S.Value}:
  %Equal.sym(Bool,Cmp.is_gt(Z.compare(1n+j,at)),Nat.is_lt(at,1n+j),ordered(1n+j,at,below,low)) :
    {S.choose(S.bit(_),more,result(xs,1n+j)) ==
     result(Bool.pick(Rows(),Nat.is_gt(1n+j,at),data,xs),at) : S.Value}
  %Equal.sym(Bool,Nat.is_gt(1n+j,at),Nat.is_lt(at,1n+j),E.flipped(at,1n+j)) :
    {S.choose(S.bit(Nat.is_lt(at,1n+j)),more,result(xs,1n+j)) ==
     result(Bool.pick(Rows(),_,data,xs),at) : S.Value}
  turn(xs,at,j,more,data,near,Nat.is_lt(at,1n+j),{==},later)

def Turned(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +i: Nat, +old: S.Value) -> Data:
  {S.choose(S.bit(Cmp.is_gt(Z.compare(i,at))),
     resume(fuel,copy(xs,i,old),at,start,v,n,old),result(xs,i)) ==
   result(L.shift(i,xs,at),at) : S.Value}

def proceed(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +i: Nat,
            next: Turned(fuel,xs,at,start,v,n,i,X.minus(S.word(i),S.Exact{}))) ->
  Moved(1n+fuel,xs,at,start,v,n,i):
  +old = X.minus(S.word(i),S.Exact{})
  +body = S.choose(S.bit(Cmp.is_gt(Z.compare(i,at))),
    resume(fuel,copy(xs,i,old),at,start,v,n,old),result(xs,i))
  %Equal.sym(S.Value,slide(1n+fuel,xs,at,start,v,n,S.word(i)),body,step(fuel,xs,at,start,v,n,i)) :
    {_ == result(L.shift(i,xs,at),at) : S.Value}
  next

def branch(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +j: Nat,
           +old: S.Value, +moved: {old == S.word(j) : S.Value},
           +low: {Z.high(63n,at) == False{} : Bool}, +below: {Z.high(63n,1n+j) == False{} : Bool},
           +here: {Nat.is_lt(1n+j,S.rows(xs)) == True{} : Bool},
           +near: {Nat.is_lt(at,2n+j) == True{} : Bool},
           later: @earlier:{Nat.is_lt(at,1n+j) == True{} : Bool} ->
              Moved(fuel,S.replaced(xs,1n+j,0n,L.cell(xs,j)),at,start,v,n,j)) ->
  Turned(fuel,xs,at,start,v,n,1n+j,old):
  route(xs,at,j,resume(fuel,copy(xs,1n+j,old),at,start,v,n,old),
    L.shift(j,S.replaced(xs,1n+j,0n,L.cell(xs,j)),at),low,below,near,
    earlier => retreat(fuel,xs,at,start,v,n,j,old,moved,here,later(earlier)))

def slide_next(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +j: Nat,
               +low: {Z.high(63n,at) == False{} : Bool}, +below: {Z.high(63n,1n+j) == False{} : Bool},
               +here: {Nat.is_lt(1n+j,S.rows(xs)) == True{} : Bool},
               +near: {Nat.is_lt(at,2n+j) == True{} : Bool},
               later: @earlier:{Nat.is_lt(at,1n+j) == True{} : Bool} ->
                  Moved(fuel,S.replaced(xs,1n+j,0n,L.cell(xs,j)),at,start,v,n,j)) ->
  Moved(1n+fuel,xs,at,start,v,n,1n+j):
  proceed(fuel,xs,at,start,v,n,1n+j,
    branch(fuel,xs,at,start,v,n,j,X.minus(S.word(1n+j),S.Exact{}),X.down(j,below),
      low,below,here,near,later))

def fixed(+xs: Rows(), +j: Nat, +i: Nat, v: Nat, ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(S.replaced(xs,j,0n,v))) == True{} : Bool}:
  %Edit.length(xs,j,0n,v) : {Nat.is_lt(i,_) == True{} : Bool}
  ok

def down(j: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat,
         +low: {Z.high(63n,at) == False{} : Bool}, +bound: {Z.high(63n,j) == False{} : Bool},
         +here: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}, +near: {Nat.is_lt(at,1n+j) == True{} : Bool}) ->
  Moved(2n+j,xs,at,start,v,n,j):
  match j:
    case 0n: slide_zero(xs,at,start,v,n,near)
    case 1n++k:
      +value = L.cell(xs,k)
      slide_next(2n+k,xs,at,start,v,n,k,low,bound,here,near,
        earlier => down(k,S.replaced(xs,1n+k,0n,value),at,start,v,n,low,
          D.shorter(63n,k,1n+k,A.weaken(k,1n+k,D.lt(k,1n+k,E.last(k))),bound),
          fixed(xs,1n+k,k,value,prev(k,S.rows(xs),here)),earlier))

# The one extra row fits in a signed word. Use the high-bit bound
# before growing, so the exact decrement in the program is justified.
def added(+k: Nat, +n: Nat, small: {Z.high(k,n) == False{} : Bool}) ->
  {Z.high(1n+k,1n+n) == False{} : Bool}:
  +h = Z.weight(k)
  room : Z.Below(1n+n,Nat.add(h,h)) =
    %Equal.sym(Nat,Nat.add(h,h),1n+Nat.add(h,Z.mask(k)),A.right_succ(h,Z.mask(k))) : Z.Below(1n+n,_)
      A.room(n,h,Z.mask(k),E.below(k,n,small))
  Probe.sign(1n+k,1n+n,%O.halves(k) : Z.Below(1n+n,_) room)

def length_pick(+xs: Rows(), +ys: Rows(), b: Bool, same: {S.rows(ys) == S.rows(xs) : Nat}) ->
  {S.rows(Bool.pick(Rows(),b,ys,xs)) == S.rows(xs) : Nat}:
  match b:
    case True{}: same
    case False{}: {==}

def length(j: Nat, +xs: Rows(), +at: Nat) ->
  {S.rows(L.shift(j,xs,at)) == S.rows(xs) : Nat}:
  match j:
    case 0n: {==}
    case 1n++k:
      +v = L.cell(xs,k)
      +ys = S.replaced(xs,1n+k,0n,v)
      length_pick(xs,L.shift(k,ys,at),Nat.is_gt(1n+k,at),
        %Equal.sym(Nat,S.rows(xs),S.rows(ys),Edit.length(xs,1n+k,0n,v)) : {S.rows(L.shift(k,ys,at)) == _ : Nat}
        length(k,ys,at))

# The caller extracts the changed table from the pair and installs it
# before storing the new value at the vacated position.
def write(+data: S.Value, +owner: S.Value, at: S.Value, v: Nat) -> S.Value:
  S.bind(S.update(S.first(data),owner,174n),+next =>
    S.bind(S.second(data),+last =>
      S.chain(S.update(S.apply(~S.revise,S.member(next,174n),
        S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),S.word(v)))),next,174n),+done => done)))

def project(data: S.Value) -> S.Value:
  S.bind(data,+pair =>
    S.bind(S.first(pair),+record =>
      S.bind(S.second(pair),+last => S.apply(~S.pair,S.member(record,174n),last))))

def finish(data: S.Value, before: Rows(), at: Nat, v: Nat) -> S.Value:
  S.bind(project(data),+pair => write(pair,rec(before),S.word(at),v))

def store_last(+xs: Rows(), +ys: Rows(), +at: Nat, +v: Nat,
               +room: {Nat.is_lt(at,S.rows(ys)) == True{} : Bool}) ->
  {finish(result(ys,at),xs,at,v) == rec(S.replaced(ys,at,0n,v)) : S.Value}:
  %Equal.sym(S.Value,put(ys,at,S.word(v)),rec(S.replaced(ys,at,0n,v)),store(ys,at,v,room)) : {S.chain(_, +done => done) == rec(S.replaced(ys,at,0n,v)) : S.Value}
  {==}

def moved(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat,
          +count: {S.rows(xs) == 1n+n : Nat},
          +small: {Z.high(63n,n) == False{} : Bool},
          +right: {Nat.is_lt(at,1n+n) == True{} : Bool}) ->
  {finish(slide(2n+n,xs,at,start,v,n,S.word(n)),xs,at,v) ==
    rec(S.replaced(L.shift(n,xs,at),at,0n,v)) : S.Value}:
  +ys = L.shift(n,xs,at)
  +end : {Nat.is_lt(n,S.rows(xs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(xs),1n+n,count) : {Nat.is_lt(n,_) == True{} : Bool}
    E.last(n)
  +valid : {Nat.is_lt(at,S.rows(ys)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(ys),S.rows(xs),length(n,xs,at)) : {Nat.is_lt(at,_) == True{} : Bool}
    %Equal.sym(Nat,S.rows(xs),1n+n,count) : {Nat.is_lt(at,_) == True{} : Bool}
    right
  +low = D.shorter(63n,at,n,D.lt(at,1n+n,right),small)
  %Equal.sym(S.Value,slide(2n+n,xs,at,start,v,n,S.word(n)),result(ys,at),
    down(n,xs,at,start,v,n,low,small,end,right)) :
    {finish(_,xs,at,v) == rec(S.replaced(ys,at,0n,v)) : S.Value}
  store_last(xs,ys,at,v,valid)

# After pushing, the source computes the last slot as len - 1
# and allows the backwards loop one more round than the new length.
def tail(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +m: Nat) -> S.Value:
  S.chain(X.minus(S.word(m),S.Exact{}),+slot =>
    finish(slide(1n+m,xs,at,start,v,n,slot),xs,at,v))

def Shifted(+fuel: Nat, +xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +pos: S.Value) -> Data:
  {S.chain(pos,+j => finish(slide(fuel,xs,at,start,v,n,j),xs,at,v)) ==
    rec(S.replaced(L.shift(n,xs,at),at,0n,v)) : S.Value}

def from_slot(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +pos: S.Value,
              +count: {S.rows(xs) == 1n+n : Nat},
              +fit: {Z.high(32n,n) == False{} : Bool},
              +right: {Nat.is_lt(at,1n+n) == True{} : Bool},
              slot: {pos == S.word(n) : S.Value}) ->
  Shifted(2n+n,xs,at,start,v,n,pos):
  +out = rec(S.replaced(L.shift(n,xs,at),at,0n,v))
  %Equal.sym(S.Value,pos,S.word(n),slot) :
    {S.chain(_,+j => finish(slide(2n+n,xs,at,start,v,n,j),xs,at,v)) == out : S.Value}
  moved(xs,at,start,v,n,count,E.above(31n,32n,n,fit),right)

def prior(+n: Nat, +m: Nat, count: {m == 1n+n : Nat}, fit: {Z.high(32n,n) == False{} : Bool}) ->
  {X.minus(S.word(m),S.Exact{}) == S.word(n) : S.Value}:
  %Equal.sym(Nat,m,1n+n,count) : {X.minus(S.word(_),S.Exact{}) == S.word(n) : S.Value}
  X.down(n,added(62n,n,E.above(30n,32n,n,fit)))

def enough_fuel(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat, +pos: S.Value,
                +count: {S.rows(xs) == 1n+n : Nat},
                +fit: {Z.high(32n,n) == False{} : Bool},
                +right: {Nat.is_lt(at,1n+n) == True{} : Bool},
                slot: {pos == S.word(n) : S.Value}) ->
  Shifted(1n+S.rows(xs),xs,at,start,v,n,pos):
  %Equal.sym(Nat,S.rows(xs),1n+n,count) : Shifted(1n+_,xs,at,start,v,n,pos)
  from_slot(xs,at,start,v,n,pos,count,fit,right,slot)

def extended(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat, +n: Nat,
             +count: {S.rows(xs) == 1n+n : Nat},
             +fit: {Z.high(32n,n) == False{} : Bool},
             +right: {Nat.is_lt(at,1n+n) == True{} : Bool}) ->
  Shifted(1n+S.rows(xs),xs,at,start,v,n,X.minus(S.word(S.rows(xs)),S.Exact{})):
  enough_fuel(xs,at,start,v,n,X.minus(S.word(S.rows(xs)),S.Exact{}),count,fit,right,
    prior(n,S.rows(xs),count,fit))

def insert(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat) -> S.Value:
  tail(L.grow(xs,v),at,start,v,S.rows(xs),S.rows(L.grow(xs,v)))

# Reaching an equal depth keeps the original table. At the end
# short-circuiting avoids the out-of-range load altogether.
def answer(+xs: Rows(), +at: Nat, +v: Nat) -> Rows():
  S.replaced(L.shift(S.rows(xs),L.grow(xs,v),at),at,0n,v)

def check(+xs: Rows(), +at: Nat, +v: Nat, +in_range: Bool) -> S.Value:
  S.choose(S.bit(in_range),
    S.binary(S.Eq{},S.Exact{},S.within(in_range,S.word(L.cell(xs,at))),S.word(v)),
    S.bit(False{}))

def select(+xs: Rows(), +ys: Rows(), +more: S.Value, same: Bool, proof: {more == rec(ys) : S.Value}) ->
  {S.choose(S.bit(same),rec(xs),more) == rec(Bool.pick(Rows(),same,xs,ys)) : S.Value}:
  match same:
    case True{}: {==}
    case False{}: proof

def decide(+xs: Rows(), +at: Nat, +v: Nat, +start: Nat, inside: Bool,
           done: {insert(xs,at,start,v) == rec(answer(xs,at,v)) : S.Value}) ->
  {S.choose(check(xs,at,v,inside),rec(xs),insert(xs,at,start,v)) ==
    rec(Bool.pick(Rows(),Bool.and(inside,Nat.is_eq(L.cell(xs,at),v)),xs,answer(xs,at,v))) : S.Value}:
  match inside:
    case True{}: select(xs,answer(xs,at,v),insert(xs,at,start,v),Nat.is_eq(L.cell(xs,at),v),done)
    case False{}: done

def found_at(+xs: Rows(), +at: Nat, +start: Nat, +v: Nat,
             +fit: {Z.high(32n,S.rows(xs)) == False{} : Bool},
             +right: {Nat.is_lt(at,1n+S.rows(xs)) == True{} : Bool}) ->
  {S.choose(S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.rows(xs)))),
     S.binary(S.Eq{},S.Exact{},cell(xs,at),S.word(v)),S.bit(False{})),rec(xs),insert(xs,at,start,v)) ==
    rec(L.insert(xs,at,v)) : S.Value}:
  +n = S.rows(xs)
  +lt = D.signed(at,n,E.above(31n,32n,n,fit),D.lt(at,1n+n,right))
  %Equal.sym(Cmp,Z.compare(at,n),Nat.cmp(at,n),lt) :
    {S.choose(S.choose(S.bit(Cmp.is_lt(_)),S.binary(S.Eq{},S.Exact{},cell(xs,at),S.word(v)),
       S.bit(False{})),rec(xs),insert(xs,at,start,v)) == rec(L.insert(xs,at,v)) : S.Value}
  decide(xs,at,v,start,Nat.is_lt(at,n),
    extended(L.grow(xs,v),at,start,v,n,N.length(xs,[S.Scalar{v}]),fit,right))

# The search result is bound twice in the translated loop. Carry
# the saved value through to the next loop without recomputing it.
def stash(+xs: Rows(), +at: S.Value, +saved: S.Value, +start: Nat, +v: Nat) -> S.Value:
  +ys = L.grow(xs,v)
  S.chain(X.minus(S.word(S.rows(ys)),S.Exact{}),+slot =>
    S.bind(project(M.loop0_1(1n+S.rows(ys),rec(ys),S.word(start),S.word(v),at,
      S.word(S.rows(xs)),saved,slot)),+pair => write(pair,rec(ys),at,v)))

def after(+xs: Rows(), +start: Nat, +v: Nat, +index: S.Value) -> S.Value:
  S.bind(S.bind(index,+found => S.bind(found,+at => at)),+saved =>
    S.bind(saved,+at =>
      S.choose(S.binary(S.And{},S.Exact{},
        S.binary(S.SignedLt{},S.Exact{},at,S.word(S.rows(xs))),
        S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,at,S.word(0n))),S.word(v))),
        rec(xs),stash(xs,at,saved,start,v))))

def located(+xs: Rows(), +start: Nat, +v: Nat, +at: Nat, +position: S.Value,
            +fit: {Z.high(32n,S.rows(xs)) == False{} : Bool},
            got: Found(position,at,S.rows(xs))) ->
  {after(xs,start,v,position) == rec(L.insert(xs,at,v)) : S.Value}:
  (pos,right) = got
  %Equal.sym(S.Value,position,S.word(at),pos) :
    {after(xs,start,v,_) == rec(L.insert(xs,at,v)) : S.Value}
  found_at(xs,at,start,v,fit,right)

def enough(+i: Nat, +n: Nat) -> {Nat.is_le(n,Nat.add(i,n)) == True{} : Bool}:
  %Equal.sym(Nat,Nat.add(i,n),Nat.add(n,i),A.swap(i,n)) : {Nat.is_le(n,_) == True{} : Bool}
  T.le(n,Nat.add(n,i),A.room(n,1n+n,i,D.lt(n,1n+n,E.last(n))))

def searched(+xs: Rows(), +start: Nat, +v: Nat) -> S.Value:
  after(xs,start,v,search(1n+S.rows(xs),xs,S.word(start),v,S.word(start)))

def positive(+xs: Rows(), +start: Nat, +v: Nat,
             +right: {Nat.is_le(start,S.rows(xs)) == True{} : Bool},
             +fit: {Z.high(32n,S.rows(xs)) == False{} : Bool}) ->
  {searched(xs,start,v) == rec(L.insert(xs,L.find(S.rows(xs),xs,start,v),v)) : S.Value}:
  +n = S.rows(xs)
  +here : {Nat.is_lt(start,1n+n) == True{} : Bool} =
    %Equal.sym(Bool,Nat.is_lt(start,1n+n),Nat.is_le(start,n),Z.closed(start,n)) : {_ == True{} : Bool}
    right
  located(xs,start,v,L.find(n,xs,start,v),search(1n+n,xs,S.word(start),v,S.word(start)),fit,
    find(n,xs,S.word(start),v,start,E.above(31n,32n,n,fit),here,enough(start,n)))

def admit(+xs: Rows(), +start: Nat, +v: Nat, bound: Bool,
          +same: {Nat.is_le(start,S.rows(xs)) == bound : Bool},
          ok: {S.choose(S.bit(bound),S.bit(Bool.not(Z.high(32n,S.rows(xs)))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {searched(xs,start,v) == rec(L.insert(xs,L.find(S.rows(xs),xs,start,v),v)) : S.Value}:
  match bound:
    case True{}: positive(xs,start,v,same,D.fits(Z.high(32n,S.rows(xs)),ok))
    case False{}:
      Empty.absurd({searched(xs,start,v) == rec(L.insert(xs,L.find(S.rows(xs),xs,start,v),v)) : S.Value},
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_) Unit{})

def run(+xs: Rows(), +i: Nat, +v: Nat, skip: Bool,
          ok: {S.choose(S.bit(skip),S.bit(True{}),
            S.choose(S.bit(Nat.is_le(i,S.rows(xs))),S.bit(Bool.not(Z.high(32n,S.rows(xs)))),S.bit(False{}))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(skip),rec(xs),searched(xs,i,v)) ==
    rec(Bool.pick(Rows(),skip,xs,L.insert(xs,L.find(S.rows(xs),xs,i,v),v))) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}: admit(xs,i,v,Nat.is_le(i,S.rows(xs)),{==},ok)

def translation(+xs: Rows(), +start: Nat, +v: Nat) ->
  {M.run(xs,start,v) == G.eval(C.tree(),C.inputs(xs,start,v),S.Exact{}) : S.Value}:
  Agreement.translation(xs,start,v)

def L.inserted(xs,start,v,ok):
  +d = S.bits64(v)
  run(xs,S.bits64(start),d,Cmp.is_le(Z.compare(d,0n)),ok)

def Safety.total(xs,start,v,ok):
  +xs = xs
  +start = start
  +v = v
  (L.output(xs,S.bits64(start),S.bits64(v)),L.inserted(xs,start,v,ok))

def Safety.satisfiable():
  ([[3n],[8n]],(0n,(5n,{==})))
