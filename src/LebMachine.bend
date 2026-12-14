import Base
import ./Finite.bend as N
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Groups.bend as F
import ./Leb.bend as D
import ./LebWrite.bend as P
import ./Mask.bend as M
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L
import ./Store.bend as T
import ./Wasm.bend as W

def selected(+ls: W.Locals, +i: Nat, +j: Nat, b: Bool, p: {Nat.is_eq(i,j) == b : Bool}) ->
  {Bool.pick(W.Slot,b,W.get(ls,j),W.get(ls,i)) == W.get(ls,i) : W.Slot}:
  match b:
    case True{}:
      %N.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},p) : N.Passed(Some{_}) Unit{}) : {W.get(ls,_) == W.get(ls,i) : W.Slot}
      {==}
    case False{}:
      {==}

def view(+ls: W.Locals, +i: Nat, +key: Nat) ->
  {W.get(W.refresh(key,ls),i) == W.get(ls,i) : W.Slot}:
  selected(ls,i,key,Nat.is_eq(i,key),{==})

law visible:
  for body: W.Code
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.window(body,ls),i) == W.get(ls,i) : W.Slot}

def visible(body,ls,i):
  +n = W.first_local(body)
  +saved = W.refresh(0n,ls)
  +frame = W.refresh(2n,saved)
  %view(ls,i,0n) : {W.get(W.refresh(n,frame),i) == _ : W.Slot}
  %view(saved,i,2n) : {W.get(W.refresh(n,frame),i) == _ : W.Slot}
  view(frame,i,n)

# The optimized form saves global zero in local 2 and allocates an
# eight-byte frame for the inlined two-byte fast path.
type Layout is Data:
  Framed{remaining: Nat}
  Bare{remaining: Nat}

def budget(k: Layout) -> Nat:
  match k:
    case Bare{n}:
      n
    case Framed{n}:
      n

def layout_in(code: W.Code, remaining: Nat) -> Layout:
  match code:
    case W.Step{W.ReadFrame{},tail}:
      Framed{remaining}
    case _:
      Bare{remaining}

def layout(code: W.Code) -> Layout:
  layout_in(code,W.scratch())

# Propose a scratch allowance from the caller's prologue. The proof
# at each call site must match this to the actual live allocation.
def allowance(caller: W.Code) -> Nat:
  match caller:
    case W.Step{W.ReadFrame{},W.Step{W.Tee{i},W.Step{W.Small32{n},W.Step{W.Add32{},tail}}}}:
      Bool.pick(Nat,W.looping(tail),W.scratch(),Nat.sub(W.scratch(),n))
    case _:
      W.scratch()

def found(a: W.Code, b: W.Code) -> W.Code:
  match a:
    case W.End{}:
      b
    case c:
      c

# These projections only suggest an invariant. Definitional equality
# with the execution of the entire encoded program is required below.
def body(code: W.Code) -> W.Code:
  match code:
    case W.End{}:
      W.End{}
    case W.Step{i,tail}:
      body(tail)
    case W.Call{i,arity,callee,tail}:
      body(tail)
    case W.Block{inner,tail}:
      found(body(inner),body(tail))
    case W.Loop{inner,tail}:
      inner
    case W.If32{yes,no,tail}:
      body(tail)
    case W.If64{yes,no,tail}:
      body(tail)
    case W.IfVoid{yes,tail}:
      body(tail)

def counter(k: Layout) -> Nat:
  match k:
    case Bare{n}:
      8n
    case Framed{n}:
      10n

def top(k: Layout) -> Nat:
  match k:
    case Bare{n}:
      0n
    case Framed{n}:
      8n

def epilogue(k: Layout) -> W.Code:
  match k:
    case Bare{n}:
      W.End{}
    case Framed{n}:
      W.Step{W.Get{2n},W.Step{W.WriteFrame{},W.End{}}}

def final(k: Layout, f: W.Flow, m: Nat, limit: Nat) -> S.Value:
  match k:
    case Bare{n}:
      W.observe(f)
    case Framed{+n}:
      W.observe(W.limited_in(epilogue(Framed{n}),f,m,limit,n))

def finish(+k: Layout, flow: W.Flow, +m: Nat) -> S.Value:
  skip = W.limited_in(W.Step{W.Unreachable{},W.End{}},W.leave(flow),m,10n,budget(k))
  final(k,W.leave(skip),m,10n)

def output(ptr: Nat, xs: List<&2,Nat>) -> W.Slot:
  W.Output{ptr,xs,10n,W.Unknown{}}

def saved(k: Layout, ls: W.Locals) -> W.Slot:
  match k:
    case Bare{n}:
      W.get(ls,2n)
    case Framed{n}:
      W.Frame{0n}

def seed(+k: Layout, +ls: W.Locals, ptr: Nat, xs: List<&2,Nat>, x: Nat) -> W.Locals:
  W.SetAt{counter(k),W.Wide{x},W.SetAt{2n,saved(k,ls),W.SetAt{0n,output(ptr,xs),ls}}}

def state(k: Layout, xs: List<&2,Nat>, ys: List<&2,Nat>, len: Nat, cursor: Nat) -> W.State:
  area : W.Workspace = W.Area{top(k),W.BaseLocals{},W.Unknown{}}
  W.Writing{W.Saved{},xs,ys,len,cursor,10n,area}

def attempt(n: Nat, +k: Layout, +ops: W.Code, ls: W.Locals, ptr: Nat,
            +xs: List<&2,Nat>, ys: List<&2,Nat>, x: Nat, len: Nat, cursor: Nat, +m: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+i:
      +i = i
      start = seed(k,ls,ptr,xs,x)
      first = W.scheduled(i,ops,start,state(k,xs,ys,len,cursor),m)
      finish(k,W.rounds(i,ops,first,m),m)

def low(x: Nat) -> Nat:
  B.low(8n,B.low(32n,x))

def digit(x: Nat) -> Nat:
  low(B.masked(64n,x,127n))

def flagged(x: Nat) -> Nat:
  F.combine(32n,digit(x),128n)

def temporary(k: Layout) -> Nat:
  match k:
    case Bare{n}:
      2n
    case Framed{n}:
      3n

# The exact versions of the locals at the back edge. The optional
# second write to the byte local happens when the quotient is nonzero.
def registers(+k: Layout, ls: W.Locals, ptr: Nat, xs: List<&2,Nat>, +x: Nat, +q: Nat,
              +i: Nat, +end: Nat, marked: Bool) -> W.Locals:
  +b = temporary(k)
  init : W.Locals = W.SetAt{b,W.Small{digit(x)},ls}
  +div : W.Locals = W.SetAt{counter(k),W.Wide{q},init}
  flag = Bool.pick(W.Locals,marked,W.SetAt{b,W.Small{flagged(x)},div},div)
  dest : W.Locals = W.SetAt{1n+b,output(ptr,xs),flag}
  used : W.Locals = W.SetAt{2n+b,W.Used{1n+i,10n},dest}
  amount : W.Locals = W.SetAt{1n+counter(k),W.Long{1n},used}
  pool : W.Locals = W.SetAt{3n+b,W.Pool{},amount}
  base : W.Locals = W.SetAt{4n+b,W.Frontier{i,10n},pool}
  W.SetAt{5n+b,W.Frontier{end,10n},base}

def valid(+i: Nat, +end: Nat, +ys: List<&2,Nat>, next: S.Value) -> S.Value:
  +room = S.bit(Nat.is_le(end,10n))
  fresh = Bool.and(Nat.is_eq(i,S.count(ys)),Nat.is_lt(i,10n))
  S.choose(S.bit(Nat.is_lt(i,10n)),
    S.choose(room,S.choose(room,S.choose(S.bit(fresh),next,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def returned(xs: List<&2,Nat>, +ys: List<&2,Nat>, len: Nat, cursor: Nat) -> S.Value:
  ok = Bool.and(Nat.is_eq(len,S.count(ys)),Nat.is_eq(cursor,S.count(ys)))
  S.choose(S.bit(ok),S.Good{S.Buffer{xs,ys}},S.Fault{})

def append(n: Nat, +k: Layout, ops: W.Code, ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
           +ys: List<&2,Nat>, +x: Nat, +i: Nat, m: Nat, +marked: Bool) -> S.Value:
  +end = Nat.add(i,1n)
  +q = B.high(7n,x)
  byte = Bool.pick(Nat,marked,flagged(x),digit(x))
  +next = S.append(ys,byte)
  start = seed(k,ls,ptr,xs,x)
  updated = registers(k,start,ptr,xs,x,q,i,end,marked)
  valid(i,end,ys,S.choose(S.bit(Nat.is_ne(q,0n)),
    attempt(n,k,ops,updated,ptr,xs,next,q,1n+i,end,m),
    returned(xs,next,1n+i,end)))

def transition(+n: Nat, +k: Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
               +ys: List<&2,Nat>, +x: Nat, +i: Nat, +m: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_eq(B.high(7n,x),0n)),
    append(n,k,ops,ls,ptr,xs,ys,x,i,m,False{}),
    append(n,k,ops,ls,ptr,xs,ys,x,i,m,True{}))

# Both the arithmetic for incrementing the arena cursor and the length
# of the list after appending a byte must equal the new header length.
def increment(+i: Nat) -> {Nat.add(i,1n) == 1n+i : Nat}:
  A.swap(i,1n)

def length(+ys: List<&2,Nat>, b: Nat) ->
  {S.count(S.append(ys,b)) == 1n+S.count(ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case h <> t:
      %length(t,b) : {1n+S.count(S.append(t,b)) == 1n+_ : Nat}
      {==}

def fit(+i: Nat, +limit: Nat) -> {Nat.is_le(1n+i,limit) == Nat.is_lt(i,limit) : Bool}:
  match i limit:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      L.empty(b)
    case 1n+y 0n:
      {==}
    case 1n+y 1n+b:
      fit(y,b)

def cleared(+i: Nat, +answer: S.Value, pass: {Nat.is_lt(i,10n) == True{} : Bool}) ->
  {S.choose(S.bit(Nat.is_lt(i,10n)),
    S.choose(S.bit(Nat.is_le(1n+i,10n)),S.choose(S.bit(Nat.is_le(1n+i,10n)),
      S.choose(S.bit(Bool.and(Nat.is_eq(i,i),Nat.is_lt(i,10n))),answer,S.Fault{}),
      S.Fault{}),S.Fault{}),S.Fault{}) == answer : S.Value}:
  +open = S.bit(Nat.is_lt(i,10n))
  +room = S.bit(Nat.is_le(1n+i,10n))
  +store = S.bit(Bool.and(Nat.is_eq(i,i),Nat.is_lt(i,10n)))
  +goal = S.choose(open,S.choose(room,S.choose(room,S.choose(store,answer,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})
  %pass : {goal == S.choose(S.bit(_),
    S.choose(S.bit(_),S.choose(S.bit(_),S.choose(S.bit(_),answer,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) : S.Value}
  %fit(i,10n) : {goal ==
    S.choose(open,S.choose(S.bit(_),S.choose(S.bit(_),S.choose(open,answer,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) : S.Value}
  %T.same(i) : {goal == S.choose(open,S.choose(room,S.choose(room,
    S.choose(S.bit(Bool.and(_,Nat.is_lt(i,10n))),answer,S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}) : S.Value}
  {==}

def allowed(+ys: List<&2,Nat>, +answer: S.Value,
            pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool}) ->
  {valid(S.count(ys),Nat.add(S.count(ys),1n),ys,answer) == answer : S.Value}:
  +i = S.count(ys)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,increment(i)) :
    {valid(i,_,ys,answer) == answer : S.Value}
  cleared(i,answer,pass)

def closed(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {returned(xs,ys,S.count(ys),S.count(ys)) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  %T.same(S.count(ys)) :
    {returned(xs,ys,S.count(ys),S.count(ys)) ==
      S.choose(S.bit(Bool.and(_,_)),S.Good{S.Buffer{xs,ys}},S.Fault{}) : S.Value}
  {==}

def current(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +b: Nat) ->
  {returned(xs,S.append(ys,b),1n+S.count(ys),Nat.add(S.count(ys),1n)) ==
    S.Good{S.Buffer{xs,S.append(ys,b)}} : S.Value}:
  +i = S.count(ys)
  +bs = S.append(ys,b)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,increment(i)) :
    {returned(xs,bs,1n+i,_) == S.Good{S.Buffer{xs,bs}} : S.Value}
  %length(ys,b) : {returned(xs,bs,_,_) == S.Good{S.Buffer{xs,bs}} : S.Value}
  closed(xs,bs)

def narrow(+x: Nat) -> {low(x) == B.low(8n,x) : Nat}:
  M.lower(8n,24n,x)

def plain(+x: Nat) -> {digit(x) == B.low(7n,x) : Nat}:
  %M.retain(7n,1n,x) : {digit(x) == _ : Nat}
  %M.low_mask(7n,57n,x) : {digit(x) == B.low(8n,_) : Nat}
  narrow(B.masked(64n,x,127n))

def marked(+x: Nat) -> {flagged(x) == 128n+B.low(7n,x) : Nat}:
  %Equal.sym(Nat,digit(x),B.low(7n,x),plain(x)) :
    {F.combine(32n,_,128n) == 128n+B.low(7n,x) : Nat}
  F.tag(24n,B.low(7n,x),B.low_fits(7n,x))

def Room(n: Nat, +i: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+w:
      {Nat.is_lt(i,10n) == True{} : Bool} & Room(w,1n+i)

def capacity() -> Room(10n,0n):
  ({==},({==},({==},({==},({==},({==},({==},({==},({==},({==},Unit{}))))))))))

def run(n: Nat, k: Layout, ops: W.Code, ls: W.Locals, ptr: Nat, xs: List<&2,Nat>,
        +ys: List<&2,Nat>, x: Nat, m: Nat) -> S.Value:
  attempt(n,k,ops,ls,ptr,xs,ys,x,S.count(ys),S.count(ys),m)

def restart(+n: Nat, +k: Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
            +ys: List<&2,Nat>, +b: Nat, +q: Nat, +m: Nat) ->
  {attempt(n,k,ops,ls,ptr,xs,S.append(ys,b),q,1n+S.count(ys),Nat.add(S.count(ys),1n),m) ==
   run(n,k,ops,ls,ptr,xs,S.append(ys,b),q,m) : S.Value}:
  +i = S.count(ys)
  +bs = S.append(ys,b)
  +goal = run(n,k,ops,ls,ptr,xs,bs,q,m)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,increment(i)) :
    {attempt(n,k,ops,ls,ptr,xs,bs,q,1n+i,_,m) == goal : S.Value}
  %length(ys,b) : {attempt(n,k,ops,ls,ptr,xs,bs,q,_,_,m) == goal : S.Value}
  {==}

def post(n: Nat, k: Layout, ops: W.Code, ls: W.Locals, ptr: Nat, +xs: List<&2,Nat>,
         +ys: List<&2,Nat>, b: Nat, +q: Nat, m: Nat) -> S.Value:
  +i = S.count(ys)
  +end = Nat.add(i,1n)
  +next = S.append(ys,b)
  valid(i,end,ys,S.choose(S.bit(Nat.is_ne(q,0n)),
    attempt(n,k,ops,ls,ptr,xs,next,q,1n+i,end,m),
    returned(xs,next,1n+i,end)))

def exit(n: Nat, k: Layout, ops: W.Code, ls: W.Locals, ptr: Nat, +xs: List<&2,Nat>,
         +ys: List<&2,Nat>, +b: Nat, m: Nat, pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool}) ->
  {post(n,k,ops,ls,ptr,xs,ys,b,0n,m) == S.Good{S.Buffer{xs,S.append(ys,b)}} : S.Value}:
  +i = S.count(ys)
  +next = S.append(ys,b)
  %current(xs,ys,b) :
    {post(n,k,ops,ls,ptr,xs,ys,b,0n,m) == _ : S.Value}
  allowed(ys,returned(xs,next,1n+i,Nat.add(i,1n)),pass)

def continue_loop(+n: Nat, +k: Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat,
                  +xs: List<&2,Nat>, +ys: List<&2,Nat>, +b: Nat, +y: Nat, +m: Nat,
                  pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool}) ->
  {post(n,k,ops,ls,ptr,xs,ys,b,1n+y,m) == run(n,k,ops,ls,ptr,xs,S.append(ys,b),1n+y,m) : S.Value}:
  +i = S.count(ys)
  +next = S.append(ys,b)
  %restart(n,k,ops,ls,ptr,xs,ys,b,1n+y,m) :
    {post(n,k,ops,ls,ptr,xs,ys,b,1n+y,m) == _ : S.Value}
  allowed(ys,attempt(n,k,ops,ls,ptr,xs,next,1n+y,1n+i,Nat.add(i,1n),m),pass)

def moves(+n: Nat, +k: Layout, +ops: W.Code, already: W.Locals, again: W.Locals, +ptr: Nat,
          +xs: List<&2,Nat>, +ys: List<&2,Nat>, a: Nat, b: Nat, +q: Nat, +m: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_eq(q,0n)),
    post(n,k,ops,already,ptr,xs,ys,a,q,m),post(n,k,ops,again,ptr,xs,ys,b,q,m))

# The two tests of the quotient must agree. On a zero quotient the
# unmarked byte is final. Otherwise the high-bit branch must continue.
def decide(+n: Nat, +k: Layout, +ops: W.Code, +already: W.Locals, +again: W.Locals, +ptr: Nat,
           +xs: List<&2,Nat>, +ys: List<&2,Nat>, +lo: Nat, +q: Nat, +m: Nat,
           fit: Z.Below(q,Z.weight(D.bits(n))),
           pass: {Nat.is_lt(S.count(ys),10n) == True{} : Bool},
           room: Room(n,1n+S.count(ys)),
           ih: D.Fits(n,q) -> Room(n,S.count(S.append(ys,128n+lo))) ->
             {run(n,k,ops,again,ptr,xs,S.append(ys,128n+lo),q,m) ==
              S.Good{S.Buffer{xs,S.concat(S.append(ys,128n+lo),D.encode(n,q))}} : S.Value}) ->
  {moves(n,k,ops,already,again,ptr,xs,ys,lo,128n+lo,q,m) ==
   S.Good{S.Buffer{xs,S.concat(ys,D.emit(lo,q,D.encode(n,q)))}} : S.Value}:
  match q:
    case 0n:
      %P.last(ys,lo) :
        {post(n,k,ops,already,ptr,xs,ys,lo,0n,m) == S.Good{S.Buffer{xs,_}} : S.Value}
      exit(n,k,ops,already,ptr,xs,ys,lo,m,pass)
    case 1n+y:
      +y = y
      +bs = S.append(ys,128n+lo)
      +before = post(n,k,ops,again,ptr,xs,ys,128n+lo,1n+y,m)
      +after = run(n,k,ops,again,ptr,xs,bs,1n+y,m)
      %P.more(ys,128n+lo,D.encode(n,1n+y)) :
        {before == S.Good{S.Buffer{xs,_}} : S.Value}
      %Equal.sym(S.Value,before,after,continue_loop(n,k,ops,again,ptr,xs,ys,128n+lo,y,m,pass)) :
        {_ == S.Good{S.Buffer{xs,S.concat(bs,D.encode(n,1n+y))}} : S.Value}
      ih(D.remaining(n,y,fit),
        %Equal.sym(Nat,S.count(bs),1n+S.count(ys),length(ys,128n+lo)) : Room(n,_)
        room)

def advance(+n: Nat, +k: Layout, +ops: W.Code, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>,
            +ys: List<&2,Nat>, +x: Nat, +m: Nat, fit: D.Fits(1n+n,x), room: Room(1n+n,S.count(ys)),
            ih: @+next:W.Locals -> @+bs:List<&2,Nat> -> D.Fits(n,B.high(7n,x)) -> Room(n,S.count(bs)) ->
              {run(n,k,ops,next,ptr,xs,bs,B.high(7n,x),m) ==
               S.Good{S.Buffer{xs,S.concat(bs,D.encode(n,B.high(7n,x)))}} : S.Value}) ->
  {transition(n,k,ops,ls,ptr,xs,ys,x,S.count(ys),m) ==
   S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+n,x))}} : S.Value}:
  (pass,rest) = room
  +i = S.count(ys)
  +lo = B.low(7n,x)
  +q = B.high(7n,x)
  +base = seed(k,ls,ptr,xs,x)
  +a = registers(k,base,ptr,xs,x,q,i,Nat.add(i,1n),False{})
  +b = registers(k,base,ptr,xs,x,q,i,Nat.add(i,1n),True{})
  +goal : S.Value = S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+n,x))}}
  %Equal.sym(Nat,digit(x),lo,plain(x)) : {moves(n,k,ops,a,b,ptr,xs,ys,_,flagged(x),q,m) == goal : S.Value}
  %Equal.sym(Nat,flagged(x),128n+lo,marked(x)) : {moves(n,k,ops,a,b,ptr,xs,ys,lo,_,q,m) == goal : S.Value}
  decide(n,k,ops,a,b,ptr,xs,ys,lo,q,m,D.quotient(7n,D.bits(n),x,fit),pass,rest,
    f => r => ih(b,S.append(ys,128n+lo),f,r))

# The branch to the one-byte fast path skips the second comparison.
# At both sites the compiler tests the complement with br_if.
def select(+x: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ge(x,128n)),S.choose(S.bit(Z.high(14n,x)),c,b),a)

def order(+p: Bool, +q: Bool, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {S.choose(S.bit(p),S.choose(S.bit(q),c,b),a) ==
   S.choose(S.bit(Bool.not(p)),a,S.choose(S.bit(Bool.not(q)),b,c)) : S.Value}:
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def invert(+x: Nat, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {select(x,a,b,c) == P.paths(x,a,b,c) : S.Value}:
  %Z.reverse(Nat.cmp(x,128n)) : {select(x,a,b,c) ==
    S.choose(S.bit(_),a,S.choose(S.bit(Bool.not(Z.high(14n,x))),b,c)) : S.Value}
  order(Nat.is_ge(x,128n),Z.high(14n,x),a,b,c)

def single(xs: List<&2,Nat>, x: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[low(x)]}}

def unpack(+a: Nat, +b: Nat) ->
  {W.union(a,b) == F.combine(64n,a,b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+i:
      {==}

def leading(x: Nat) -> Nat:
  low(W.union(B.masked(64n,x,127n),128n))

def pair(xs: List<&2,Nat>, +x: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[leading(x),low(S.signed_shift(x,7n))]}}

def last(+x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {low(x) == B.low(7n,x) : Nat}:
  %F.last(x,stop) : {low(_) == B.low(7n,x) : Nat}
  %Equal.sym(Nat,low(B.low(7n,x)),B.low(8n,B.low(7n,x)),narrow(B.low(7n,x))) : {_ == B.low(7n,x) : Nat}
  M.retain(7n,1n,x)

def start_byte(+x: Nat) -> {leading(x) == 128n+B.low(7n,x) : Nat}:
  +full = F.combine(64n,B.masked(64n,x,127n),128n)
  +a : Nat = 128n+B.low(7n,x)
  +v = B.masked(64n,x,127n)
  %Equal.sym(Nat,W.union(v,128n),full,unpack(v,128n)) : {low(_) == a : Nat}
  %Equal.sym(Nat,full,a,F.set(x)) : {low(_) == a : Nat}
  %Equal.sym(Nat,low(a),B.low(8n,a),narrow(a)) : {_ == a : Nat}
  B.recover(8n,a,F.high8(x))

def end_byte(+x: Nat, stop: {B.high(14n,x) == 0n : Nat} & {B.high(14n,x) == 0n : Nat}) ->
  {low(S.signed_shift(x,7n)) == B.low(7n,B.high(7n,x)) : Nat}:
  (p,q) = stop
  %Equal.sym(Nat,S.signed_shift(x,7n),B.high(7n,x),F.shifted(x,p)) :
    {low(_) == B.low(7n,B.high(7n,x)) : Nat}
  last(B.high(7n,x),q)

def first(+xs: List<&2,Nat>, +x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {single(xs,x) == S.Good{S.Buffer{xs,[B.low(7n,x)]}} : S.Value}:
  %last(x,stop) : {single(xs,x) == S.Good{S.Buffer{xs,[_]}} : S.Value}
  {==}

def second(+xs: List<&2,Nat>, +x: Nat, stop: {B.high(14n,x) == 0n : Nat}) ->
  {pair(xs,x) == S.Good{S.Buffer{xs,[128n+B.low(7n,x),B.low(7n,B.high(7n,x))]}} : S.Value}:
  %start_byte(x) : {pair(xs,x) == S.Good{S.Buffer{xs,[_,B.low(7n,B.high(7n,x))]}} : S.Value}
  %end_byte(x,R.duplicate(Nat,B.high(14n,x),0n,stop)) :
    {pair(xs,x) == S.Good{S.Buffer{xs,[leading(x),_]}} : S.Value}
  {==}

def fast(+xs: List<&2,Nat>, +x: Nat, +slow: S.Value,
         ok: {slow == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}) ->
  {select(x,single(xs,x),pair(xs,x),slow) == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}:
  +a = single(xs,x)
  +b = pair(xs,x)
  %Equal.sym(S.Value,select(x,a,b,slow),P.paths(x,a,b,slow),invert(x,a,b,slow)) :
    {_ == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}
  P.dispatch(xs,Nil{},x,a,b,slow,p => first(xs,x,p),p => second(xs,x,p),ok)

def arguments_in(base: W.Locals, ptr: Nat, xs: List<&2,Nat>, x: Nat) -> W.Locals:
  W.SetAt{1n,W.Wide{x},W.SetAt{0n,output(ptr,xs),base}}

def arguments(ptr: Nat, xs: List<&2,Nat>, x: Nat) -> W.Locals:
  arguments_in(W.BaseLocals{},ptr,xs,x)

def allocate(k: Layout, ls: W.Locals) -> W.Locals:
  match k:
    case Bare{n}:
      ls
    case Framed{n}:
      W.SetAt{3n,W.Frame{0n},W.SetAt{3n,W.Frame{8n},W.SetAt{2n,W.Frame{0n},ls}}}

def start_in(base: W.Locals, +k: Layout, ptr: Nat, xs: List<&2,Nat>, +x: Nat) -> W.Locals:
  W.SetAt{counter(k),W.Wide{x},allocate(k,arguments_in(base,ptr,xs,x))}

def start(+k: Layout, ptr: Nat, xs: List<&2,Nat>, +x: Nat) -> W.Locals:
  start_in(W.BaseLocals{},k,ptr,xs,x)

def section_in(base: W.Locals, +k: Layout, +ops: W.Code, ptr: Nat, +xs: List<&2,Nat>, +x: Nat,
            +m: Nat, +limit: Nat, fuel: Nat) -> S.Value:
  ls = start_in(base,k,ptr,xs,x)
  input = state(k,xs,Nil{},0n,0n)
  jump = W.rounds(fuel,ops,W.Jump{0n,ls,input},m)
  after = W.limited_in(W.End{},jump,m,limit,budget(k))
  skip = W.limited_in(W.Step{W.Unreachable{},W.End{}},W.leave(after),m,limit,budget(k))
  final(k,W.leave(skip),m,limit)

def section(+k: Layout, +ops: W.Code, ptr: Nat, +xs: List<&2,Nat>, +x: Nat,
            +m: Nat, +limit: Nat, fuel: Nat) -> S.Value:
  section_in(W.BaseLocals{},k,ops,ptr,xs,x,m,limit,fuel)

def entry_in(base: W.Locals, +k: Layout, ops: W.Code, ptr: Nat, +xs: List<&2,Nat>, +x: Nat, m: Nat, limit: Nat, fuel: Nat) -> S.Value:
  select(x,single(xs,x),pair(xs,x),section_in(base,k,ops,ptr,xs,x,m,limit,fuel))
