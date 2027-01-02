import Base
import ./LoopAgreement.bend as Agreement
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Requires
import ./Model.bend as M
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./ConstantWrap.bend as X
import ./Countdown.bend as Count
import ./DecimalRun.bend as D
import ./DecimalStep.bend as N
import ./Falling.bend as F
import ./FloatFold.bend as U
import ./Positive.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# i may equal the exclusive end. The longest lookahead and the
# largest cursor update both fit in the three reserved positions.
def Room(+end: Nat) -> Data:
  N.Clear(63n,3n+end)

def enough(+end: Nat,+i: Nat,here: D.Under(i,1n+end),room: Room(end)) ->
  N.Clear(63n,3n+i):
  N.flag(63n,3n+i,U.strict(3n+i,3n+end,Z.weight(63n),
    D.low(i,1n+end,here),N.small(63n,3n+end,room)))

def smaller(+i: Nat,ok: N.Clear(63n,1n+i)) -> N.Clear(63n,i):
  N.flag(63n,i,U.strict(i,1n+i,Z.weight(63n),
    A.weaken(i,1n+i,Count.reflexive(i)),N.small(63n,1n+i,ok)))

def decrement(+n: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.word(n),S.word(1n))

# At a variable operand nothing makes the kernel spell out the word's limit.
def decreasing(+n: Nat) ->
  {S.calculate_at(63n,S.Minus{},False{},S.Exact{},S.word(n),S.word(1n)) == decrement(n) : S.Value}:
  {==}

def down(+n: Nat,small: N.Clear(63n,1n+n)) -> {decrement(1n+n) == S.word(n) : S.Value}:
  %decreasing(1n+n) : {_ == S.word(n) : S.Value}
  X.subtraction(63n,n,small,{==})

def add(+i: Nat,+n: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(n))

def inc(+i: Nat,+n: Nat,+safe: N.Clear(63n,Nat.add(n,i))) ->
  {add(i,n) == S.word(Nat.add(n,i)) : S.Value}:
  +clear : N.Clear(63n,Nat.add(i,n)) =
    %Equal.sym(Nat,Nat.add(i,n),Nat.add(n,i),A.swap(i,n)) : N.Clear(63n,_)
    safe
  %A.swap(i,n) : {add(i,n) == S.word(_) : S.Value}
  P.exact(63n,i,n,(N.small(63n,Nat.add(i,n),clear),N.small(63n,Nat.add(i,n),clear)))

def one(+i: Nat,r: Room(i)) -> {add(i,1n) == S.word(1n+i) : S.Value}:
  inc(i,1n,smaller(1n+i,smaller(2n+i,r)))

def two(+i: Nat,r: Room(i)) -> {add(i,2n) == S.word(2n+i) : S.Value}:
  inc(i,2n,smaller(2n+i,r))

def three(+i: Nat,r: Room(i)) -> {add(i,3n) == S.word(3n+i) : S.Value}:
  inc(i,3n,r)

def clear(+x: Nat,r: Room(x)) -> N.Clear(63n,x):
  smaller(x,smaller(1n+x,smaller(2n+x,r)))

def more(+i: Nat,+j: Nat,ok: D.Under(i,j)) -> D.Under(i,1n+j):
  R.smaller(i,1n+j,A.weaken(i,j,D.low(i,j,ok)))

def same(+i: Nat) -> D.Under(i,1n+i):
  R.smaller(i,1n+i,Count.reflexive(i))

def before(+x: Nat,+y: Nat,+z: Nat,a: D.Under(x,y),b: D.Under(y,1n+z)) -> D.Under(x,z):
  R.smaller(x,z,U.through(x,y,z,D.low(x,y,a),D.low(y,1n+z,b)))

def until(+x: Nat,+y: Nat,+z: Nat,a: D.Under(x,1n+y),b: D.Under(y,z)) -> D.Under(x,z):
  R.smaller(x,z,U.strict(x,y,z,D.low(x,1n+y,a),D.low(y,z,b)))

def impossible(n: Nat,p: Z.Below(n,n)) -> Empty:
  match n:
    case 0n: p
    case 1n+ +m: impossible(m,p)

def offset(k: Nat,+i: Nat,+j: Nat,step: Z.Below(i,j)) ->
  Z.Below(Nat.add(k,i),Nat.add(k,j)):
  match k:
    case 0n: step
    case 1n+ +r: offset(r,i,j,step)

# All five scans get one turn for each byte and a final test.
# A caller may advance by more than one, and an escape may even
# skip past the end. Reserve the last turn in both cases.
def Fuel(k: Nat,+i: Nat,+end: Nat) -> Data:
  match k:
    case 0n: Empty
    case 1n+r: D.Under(end,1n+Nat.add(r,i))

def begin(+size: Nat,+i: Nat,+end: Nat,limit: D.Under(end,1n+size)) ->
  Fuel(1n+size,i,end):
  R.smaller(end,1n+Nat.add(size,i),A.room(end,1n+size,i,D.low(end,1n+size,limit)))

def advance(k: Nat,+i: Nat,+j: Nat,+end: Nat,active: D.Under(i,end),
            budget: Fuel(1n+k,i,end),progress: D.Under(i,j)) ->
  Fuel(k,j,end):
  match k:
    case 0n:
      impossible(end,U.strict(end,i,end,D.low(end,1n+i,budget),D.low(i,end,active)))
    case 1n+ +r:
      R.smaller(end,1n+Nat.add(r,j),
        U.through(end,2n+Nat.add(r,i),1n+Nat.add(r,j),D.low(end,2n+Nat.add(r,i),budget),
          offset(r,i,j,D.low(i,j,progress))))

def byte(+xs: List<&2,Nat>,+i: Nat) -> S.Value:
  S.apply(~S.index,S.view(xs),S.word(i))

def read(+xs: List<&2,Nat>,+i: Nat,+inside: D.Under(i,S.count(xs))) ->
  {byte(xs,i) == S.word(Count.element(xs,i)) : S.Value}:
  +x = S.word(Count.element(xs,i))
  +here = Nat.is_lt(i,S.count(xs))
  %Count.fetched(xs,i) : {S.within(here,_) == x : S.Value}
  +out = S.within(here,x)
  %Equal.sym(Bool,here,True{},inside) : {S.within(_,out) == x : S.Value}
  %Equal.sym(Bool,here,True{},inside) : {S.within(_,x) == x : S.Value}
  {==}

def program(xs: List<&2,Nat>) -> S.Value:
  S.put(0n,S.view(xs),S.blank())

def test(+i: Nat,+end: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,end))

def active(+i: Nat,+end: Nat,ri: Room(i),re: Room(end),ok: {test(i,end) == True{} : Bool}) ->
  D.Under(i,end):
  %F.plain(i,end,clear(i,ri),clear(end,re)) : {Cmp.is_lt(_) == True{} : Bool}
  ok

def inside(+xs: List<&2,Nat>,+i: Nat,+end: Nat,
           good: D.Under(i,end),bound: D.Under(end,1n+S.count(xs))) ->
  {byte(xs,i) == S.word(Count.element(xs,i)) : S.Value}:
  read(xs,i,before(i,end,S.count(xs),good,bound))

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def equals(x: S.Value,y: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,S.word(y))

def differs(x: S.Value,y: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},x,S.word(y))

def Answer(+v: S.Value) -> Type:
  (&a:S.Atom -> {v == S.Good{a} : S.Value})

def Span(+v: S.Value,+lo: Nat,+hi: Nat) -> Type:
  (&j:Nat -> {v == S.word(j) : S.Value} & D.Under(lo,1n+j) & D.Under(j,1n+hi))

def position(+i: Nat,+lo: Nat,+hi: Nat,left: D.Under(lo,1n+i),right: D.Under(i,1n+hi)) ->
  Span(S.word(i),lo,hi):
  (i,({==},left,right))

def line_condition(+running: Bool,+b: S.Value) -> S.Value:
  both(both(S.bit(running),differs(b,10n)),differs(b,13n))

def choose_line(+v: S.Value,+i: Nat,+lo: Nat,+hi: Nat,not_lf: Bool,not_cr: Bool,
                now: Span(S.word(i),lo,hi),later: Span(v,lo,hi)) ->
  Span(S.choose(both(both(S.bit(True{}),S.bit(not_lf)),S.bit(not_cr)),v,S.word(i)),lo,hi):
  match not_lf not_cr:
    case True{} True{}: later
    case True{} False{}: now
    case False{} _: now

# A line comment either stops or advances exactly one byte.
def line(k: Nat,xs: List<&2,Nat>,a: S.Value,end: Nat,d: S.Value,i: S.Value,c: S.Value) -> S.Value:
  M.loop0_1(k,program(xs),a,S.word(end),d,i,c)

def line_move(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
              v: S.Value) -> S.Value:
  S.bind(v,+j => line(k,xs,a,end,d,j,c))

def line_step(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
              running: Bool,b: S.Value,v: S.Value) -> S.Value:
  S.choose(line_condition(running,b),line_move(k,xs,a,end,d,c,v),S.word(i))

def line_test(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,+lo: Nat,
              running: Bool,same: {test(i,end) == running : Bool},
              +lower: D.Under(lo,1n+i),+upper: D.Under(i,1n+end),+bound: D.Under(end,1n+S.count(xs)),
              +room: Room(end),next: @p:D.Under(i,end) -> Span(line(k,xs,a,end,d,S.word(1n+i),c),lo,end)) ->
  Span(line_step(k,xs,a,end,d,i,c,running,byte(xs,i),add(i,1n)),lo,end):
  match running:
    case False{}: position(i,lo,end,lower,upper)
    case True{}:
      +r = enough(end,i,upper,room)
      +ok = active(i,end,r,room,same)
      +x = Count.element(xs,i)
      %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,ok,bound)) :
        Span(line_step(k,xs,a,end,d,i,c,True{},_,add(i,1n)),lo,end)
      %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
        Span(line_step(k,xs,a,end,d,i,c,True{},S.word(x),_),lo,end)
      choose_line(line(k,xs,a,end,d,S.word(1n+i),c),i,lo,end,Nat.is_ne(x,10n),Nat.is_ne(x,13n),
        position(i,lo,end,lower,upper),next(ok))

def line_scan(k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,+lo: Nat,
              +lower: D.Under(lo,1n+i),upper: D.Under(i,1n+end),+bound: D.Under(end,1n+S.count(xs)),
              +room: Room(end),budget: Fuel(k,i,end)) ->
  Span(line(k,xs,a,end,d,S.word(i),c),lo,end):
  match k:
    case 0n: Empty.absurd(Span(line(0n,xs,a,end,d,S.word(i),c),lo,end),budget)
    case 1n+ +j:
      line_test(j,xs,a,end,d,i,c,lo,test(i,end),{==},lower,upper,bound,room,
        +p => line_scan(j,xs,a,end,d,1n+i,c,lo,more(lo,1n+i,lower),p,bound,room,advance(j,i,1n+i,end,p,budget,same(i))))

# The caller leaves its cursor at the first slash. This byte
# cannot end a line comment, so the returned position is later.
def line_entry(+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
               +room: Room(end),+bound: D.Under(end,1n+S.count(xs)),+go: D.Under(i,end),
               slash: {Nat.is_eq(Count.element(xs,i),47n) == True{} : Bool}) ->
  Span(line(1n+S.count(xs),xs,a,end,d,S.word(i),c),1n+i,end):
  +size = S.count(xs)
  +x = Count.element(xs,i)
  +r = enough(end,i,more(i,end,go),room)
  +here = test(i,end)
  +ready : {here == True{} : Bool} =
    %Equal.sym(Cmp,Z.compare(i,end),Nat.cmp(i,end),F.plain(i,end,clear(i,r),clear(end,room))) :
      {Cmp.is_lt(_) == True{} : Bool}
    go
  %Equal.sym(Bool,here,True{},ready) :
    Span(line_step(size,xs,a,end,d,i,c,_,byte(xs,i),add(i,1n)),1n+i,end)
  %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,go,bound)) :
    Span(line_step(size,xs,a,end,d,i,c,True{},_,add(i,1n)),1n+i,end)
  %Count.equal(x,47n,slash) :
    Span(line_step(size,xs,a,end,d,i,c,True{},S.word(_),add(i,1n)),1n+i,end)
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Span(line_step(size,xs,a,end,d,i,c,True{},S.word(47n),_),1n+i,end)
  line_scan(size,xs,a,end,d,1n+i,c,1n+i,same(1n+i),go,bound,room,
    advance(size,i,1n+i,end,go,begin(size,i,end,bound),same(i)))

# In a quoted string the last byte may be a backslash. In that case
# the cursor can pass the end by one, but the next test cannot read it.
def close(+i: Nat,+end: Nat,at: D.Under(i,2n+end),r: Room(end)) -> N.Clear(63n,i):
  N.flag(63n,i,U.strict(i,3n+end,Z.weight(63n),
    D.low(i,4n+end,more(i,3n+end,more(i,2n+end,at))),N.small(63n,3n+end,r)))

def live(+i: Nat,+end: Nat,low: N.Clear(63n,i),r: Room(end),ok: {test(i,end) == True{} : Bool}) ->
  D.Under(i,end):
  %F.plain(i,end,low,clear(end,r)) : {Cmp.is_lt(_) == True{} : Bool}
  ok

def quote(k: Nat,xs: List<&2,Nat>,a: S.Value,end: Nat,d: S.Value,i: S.Value,c: Nat) -> S.Value:
  M.loop0_4(k,program(xs),a,S.word(end),d,i,S.word(c))

def quote_move(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: Nat,
               v: S.Value) -> S.Value:
  S.bind(v,+j => quote(k,xs,a,end,d,j,c))

def quote_step(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: Nat,
               running: Bool,+b: S.Value,u: S.Value,v: S.Value) -> S.Value:
  S.choose(both(both(S.bit(running),differs(b,c)),differs(b,10n)),
    S.choose(equals(b,92n),quote_move(k,xs,a,end,d,c,v),quote_move(k,xs,a,end,d,c,u)),S.word(i))

def escaped(+u: S.Value,+v: S.Value,+i: Nat,+lo: Nat,+hi: Nat,different: Bool,plain: Bool,escape: Bool,
            now: Span(S.word(i),lo,hi),by_one: Span(u,lo,hi),by_two: Span(v,lo,hi)) ->
  Span(S.choose(both(both(S.bit(True{}),S.bit(different)),S.bit(plain)),
    S.choose(S.bit(escape),v,u),S.word(i)),lo,hi):
  match different plain escape:
    case True{} True{} True{}: by_two
    case True{} True{} False{}: by_one
    case True{} False{} _: now
    case False{} _ _: now

def quote_test(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: Nat,+lo: Nat,
               running: Bool,same: {test(i,end) == running : Bool},
               lower: D.Under(lo,1n+i),+upper: D.Under(i,2n+end),bound: D.Under(end,1n+S.count(xs)),
               +room: Room(end),
               by_one: @p:D.Under(i,end) -> Span(quote(k,xs,a,end,d,S.word(1n+i),c),lo,1n+end),
               by_two: @p:D.Under(i,end) -> Span(quote(k,xs,a,end,d,S.word(2n+i),c),lo,1n+end)) ->
  Span(quote_step(k,xs,a,end,d,i,c,running,byte(xs,i),add(i,1n),add(i,2n)),lo,1n+end):
  match running:
    case False{}: position(i,lo,1n+end,lower,upper)
    case True{}:
      +p = live(i,end,close(i,end,upper,room),room,same)
      +r = enough(end,i,more(i,end,p),room)
      +x = Count.element(xs,i)
      %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,p,bound)) :
        Span(quote_step(k,xs,a,end,d,i,c,True{},_,add(i,1n),add(i,2n)),lo,1n+end)
      %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
        Span(quote_step(k,xs,a,end,d,i,c,True{},S.word(x),_,add(i,2n)),lo,1n+end)
      %Equal.sym(S.Value,add(i,2n),S.word(2n+i),two(i,r)) :
        Span(quote_step(k,xs,a,end,d,i,c,True{},S.word(x),S.word(1n+i),_),lo,1n+end)
      escaped(quote(k,xs,a,end,d,S.word(1n+i),c),quote(k,xs,a,end,d,S.word(2n+i),c),i,lo,1n+end,
        Nat.is_ne(x,c),Nat.is_ne(x,10n),Nat.is_eq(x,92n),
        position(i,lo,1n+end,lower,upper),by_one(p),by_two(p))

def quote_scan(k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: Nat,+lo: Nat,
               +lower: D.Under(lo,1n+i),upper: D.Under(i,2n+end),+bound: D.Under(end,1n+S.count(xs)),
               +room: Room(end),+budget: Fuel(k,i,end)) ->
  Span(quote(k,xs,a,end,d,S.word(i),c),lo,1n+end):
  match k:
    case 0n: Empty.absurd(Span(quote(0n,xs,a,end,d,S.word(i),c),lo,1n+end),budget)
    case 1n+ +j:
      quote_test(j,xs,a,end,d,i,c,lo,test(i,end),{==},lower,upper,bound,room,
        +p => quote_scan(j,xs,a,end,d,1n+i,c,lo,more(lo,1n+i,lower),more(i,end,p),
          bound,room,advance(j,i,1n+i,end,p,budget,same(i))),
        +p => quote_scan(j,xs,a,end,d,2n+i,c,lo,more(lo,2n+i,more(lo,1n+i,lower)),p,
          bound,room,advance(j,i,2n+i,end,p,budget,more(i,1n+i,same(i)))))

# In a triple-quoted string the last byte of a possible delimiter
# is tested against the end before reading any of its three bytes.
def triple(k: Nat,xs: List<&2,Nat>,a: S.Value,end: Nat,d: S.Value,i: S.Value,c: S.Value) -> S.Value:
  M.loop0_3(k,program(xs),a,S.word(end),d,i,c)

def triple_move(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
                p: S.Value) -> S.Value:
  S.bind(p,+j => triple(k,xs,a,end,d,j,c))

def at_byte(xs: List<&2,Nat>,p: S.Value) -> S.Value:
  S.apply(~S.index,S.view(xs),p)

def triple_if(+i: Nat,go: Bool,x: S.Value,y: S.Value,z: S.Value,v: S.Value) -> S.Value:
  S.choose(both(S.bit(go),S.invert(both(both(x,y),z))),v,S.word(i))

def triple_check(+i: Nat,go: Bool,x: S.Value,y: S.Value,z: S.Value,v: S.Value) -> S.Value:
  triple_if(i,go,equals(x,34n),equals(y,34n),equals(z,34n),v)

def triple_step(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
                +u: S.Value,+v: S.Value) -> S.Value:
  S.choose(both(S.binary(S.SignedLt{},S.Exact{},v,S.word(end)),
    S.invert(both(both(equals(byte(xs,i),34n),equals(at_byte(xs,u),34n)),equals(at_byte(xs,v),34n)))),
    triple_move(k,xs,a,end,d,c,u),S.word(i))

def three_quotes(+i: Nat,+lo: Nat,+end: Nat,x: Bool,y: Bool,z: Bool,+v: S.Value,
                 now: Span(S.word(i),lo,end),later: Span(v,lo,end)) ->
  Span(triple_if(i,True{},S.bit(x),S.bit(y),S.bit(z),v),lo,end):
  match x y z:
    case True{} True{} True{}: now
    case True{} True{} False{}: later
    case True{} False{} _: later
    case False{} _ _: later

def first_of_two(+i: Nat,+end: Nat,second: D.Under(1n+i,end)) -> D.Under(i,end):
  until(i,1n+i,end,more(i,1n+i,same(i)),second)

def triple_test(+xs: List<&2,Nat>,+end: Nat,+i: Nat,+lo: Nat,+v: S.Value,
                running: Bool,seen: {test(2n+i,end) == running : Bool},
                lower: D.Under(lo,1n+i),+upper: D.Under(i,1n+end),+bound: D.Under(end,1n+S.count(xs)),
                +room: Room(end),next: @p:D.Under(i,end) -> Span(v,lo,end)) ->
  Span(triple_check(i,running,byte(xs,i),byte(xs,1n+i),byte(xs,2n+i),v),lo,end):
  match running:
    case False{}: position(i,lo,end,lower,upper)
    case True{}:
      +r = enough(end,i,upper,room)
      +p2 = live(2n+i,end,smaller(2n+i,r),room,seen)
      +p1 = first_of_two(1n+i,end,p2)
      +p0 = first_of_two(i,end,p1)
      +x = Count.element(xs,i)
      +y = Count.element(xs,1n+i)
      +z = Count.element(xs,2n+i)
      %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,p0,bound)) :
        Span(triple_check(i,True{},_,byte(xs,1n+i),byte(xs,2n+i),v),lo,end)
      %Equal.sym(S.Value,byte(xs,1n+i),S.word(y),inside(xs,1n+i,end,p1,bound)) :
        Span(triple_check(i,True{},S.word(x),_,byte(xs,2n+i),v),lo,end)
      %Equal.sym(S.Value,byte(xs,2n+i),S.word(z),inside(xs,2n+i,end,p2,bound)) :
        Span(triple_check(i,True{},S.word(x),S.word(y),_,v),lo,end)
      three_quotes(i,lo,end,Nat.is_eq(x,34n),Nat.is_eq(y,34n),Nat.is_eq(z,34n),v,
        position(i,lo,end,lower,upper),next(p0))

def triple_scan(k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,+lo: Nat,
                +lower: D.Under(lo,1n+i),+upper: D.Under(i,1n+end),+bound: D.Under(end,1n+S.count(xs)),
                +room: Room(end),budget: Fuel(k,i,end)) ->
  Span(triple(k,xs,a,end,d,S.word(i),c),lo,end):
  match k:
    case 0n: Empty.absurd(Span(triple(0n,xs,a,end,d,S.word(i),c),lo,end),budget)
    case 1n+ +j:
      +r = enough(end,i,upper,room)
      %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
        Span(triple_step(j,xs,a,end,d,i,c,_,add(i,2n)),lo,end)
      %Equal.sym(S.Value,add(i,2n),S.word(2n+i),two(i,r)) :
        Span(triple_step(j,xs,a,end,d,i,c,S.word(1n+i),_),lo,end)
      triple_test(xs,end,i,lo,triple(j,xs,a,end,d,S.word(1n+i),c),test(2n+i,end),{==},lower,upper,bound,room,
        +p => triple_scan(j,xs,a,end,d,1n+i,c,lo,more(lo,1n+i,lower),p,bound,room,
          advance(j,i,1n+i,end,p,budget,same(i))))

# These choices are shared by the block comment and the outer scan.
# In both cases current is readable. Reading the next byte additionally
# requires the lookahead guard to hold.
def decide(-P: @+v:S.Value -> Type,b: Bool,+yes: S.Value,+no: S.Value,
           left: P(yes),right: P(no)) -> P(S.choose(S.bit(b),yes,no)):
  match b:
    case True{}: left
    case False{}: right

def guard_pair(first: Bool,go: Bool,second: S.Value) -> S.Value:
  both(both(S.bit(first),S.bit(go)),second)

def look(+xs: List<&2,Nat>,+i: Nat,+end: Nat,r: Room(i),room: Room(end),
         on: {test(1n+i,end) == True{} : Bool}) -> D.Under(1n+i,end):
  live(1n+i,end,smaller(1n+i,smaller(2n+i,r)),room,on)

def detect(-P: @+v:S.Value -> Type,+xs: List<&2,Nat>,+i: Nat,+end: Nat,+other: Nat,
           +yes: S.Value,+no: S.Value,first: Bool,go: Bool,on: {test(1n+i,end) == go : Bool},
           r: Room(i),room: Room(end),bound: D.Under(end,1n+S.count(xs)),
           left: @p:D.Under(1n+i,end) -> @q:{first == True{} : Bool} -> P(yes),right: P(no)) ->
  P(S.choose(guard_pair(first,go,equals(byte(xs,1n+i),other)),yes,no)):
  match first go:
    case False{} _: right
    case True{} False{}: right
    case True{} True{}:
      +p = look(xs,i,end,r,room,on)
      +y = Count.element(xs,1n+i)
      %Equal.sym(S.Value,byte(xs,1n+i),S.word(y),inside(xs,1n+i,end,p,bound)) :
        P(S.choose(guard_pair(True{},True{},equals(_,other)),yes,no))
      decide(P,Nat.is_eq(y,other),yes,no,left(p,{==}),right)

def bad_cr(cr: Bool,go: Bool,y: S.Value) -> S.Value:
  both(S.bit(cr),S.invert(both(S.bit(go),equals(y,10n))))

def carriage(-P: @+v:S.Value -> Type,+xs: List<&2,Nat>,+i: Nat,+end: Nat,
             +yes: S.Value,+no: S.Value,cr: Bool,go: Bool,on: {test(1n+i,end) == go : Bool},
             r: Room(i),room: Room(end),bound: D.Under(end,1n+S.count(xs)),
             left: P(yes),right: P(no)) ->
  P(S.choose(bad_cr(cr,go,byte(xs,1n+i)),yes,no)):
  match cr go:
    case False{} _: right
    case True{} False{}: left
    case True{} True{}:
      +p = look(xs,i,end,r,room,on)
      +y = Count.element(xs,1n+i)
      %Equal.sym(S.Value,byte(xs,1n+i),S.word(y),inside(xs,1n+i,end,p,bound)) :
        P(S.choose(bad_cr(True{},True{},_),yes,no))
      decide(P,Bool.not(Nat.is_eq(y,10n)),yes,no,left,right)

# On a bare CR the inner loop propagates an early return. A normal
# exit carries both the position and the remaining nesting depth.
def invalid() -> S.Value:
  S.boundary(True{},0n)

def stopped(bad: Bool,i: Nat,n: Nat) -> S.Value:
  match bad:
    case True{}: S.apply(~S.pair,S.bit(True{}),invalid())
    case False{}: S.apply(~S.pair,S.bit(False{}),S.apply(~S.pair,S.word(i),S.word(n)))

def Comment(+v: S.Value,+lo: Nat,+end: Nat) -> Type:
  (&bad:Bool -> (&j:Nat -> (&n:Nat ->
    {v == stopped(bad,j,n) : S.Value} & D.Under(lo,1n+j) & D.Under(j,1n+end))))

def stop(+bad: Bool,+i: Nat,+n: Nat,+lo: Nat,+end: Nat,
         lower: D.Under(lo,1n+i),upper: D.Under(i,1n+end)) ->
  Comment(stopped(bad,i,n),lo,end):
  (bad,(i,(n,({==},lower,upper))))

def comment(k: Nat,xs: List<&2,Nat>,a: S.Value,end: Nat,d: S.Value,
            i: S.Value,c: S.Value,n: S.Value) -> S.Value:
  M.loop0_2(k,program(xs),a,S.word(end),d,i,c,n)

def move(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
         +j: S.Value,next: S.Value) -> S.Value:
  S.bind(next,+n => S.bind(j,+p => comment(k,xs,a,end,d,p,c,n)))

def comment_byte(+end: Nat,+x: S.Value,+u: S.Value,+y: S.Value,
                 opening: S.Value,closing: S.Value,later: S.Value) -> S.Value:
  +h = S.binary(S.SignedLt{},S.Exact{},u,S.word(end))
  S.choose(both(equals(x,13n),S.invert(both(h,equals(y,10n)))),stopped(True{},0n,0n),
    S.choose(both(both(equals(x,47n),h),equals(y,42n)),opening,
      S.choose(both(both(equals(x,42n),h),equals(y,47n)),closing,later)))

def comment_step(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
                 +i: Nat,+n: Nat,+u: S.Value,+v: S.Value,+up: S.Value,+dn: S.Value) -> S.Value:
  comment_byte(end,byte(xs,i),u,at_byte(xs,u),
    move(k,xs,a,end,d,c,v,up),move(k,xs,a,end,d,c,v,dn),
    move(k,xs,a,end,d,c,u,S.word(n)))

def delimiters(+xs: List<&2,Nat>,+i: Nat,+lo: Nat,+end: Nat,
               +opening: S.Value,+closing: S.Value,+later: S.Value,
               +lower: D.Under(lo,1n+i),+here: D.Under(i,end),
               +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),
               start: @q:D.Under(1n+i,end) -> Comment(opening,lo,end),
               finish: @q:D.Under(1n+i,end) -> Comment(closing,lo,end),
               next: Comment(later,lo,end)) ->
  Comment(comment_byte(end,byte(xs,i),S.word(1n+i),byte(xs,1n+i),opening,closing,later),lo,end):
  +x = Count.element(xs,i)
  +y = byte(xs,1n+i)
  +h = test(1n+i,end)
  +r = enough(end,i,more(i,end,here),room)
  +f = guard_pair(Nat.is_eq(x,42n),h,equals(y,47n))
  +g = guard_pair(Nat.is_eq(x,47n),h,equals(y,42n))
  +v = S.choose(f,closing,later)
  %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,here,bound)) :
    Comment(comment_byte(end,_,S.word(1n+i),y,opening,closing,later),lo,end)
  carriage(+z => Comment(z,lo,end),xs,i,end,stopped(True{},0n,0n),S.choose(g,opening,v),
    Nat.is_eq(x,13n),h,{==},r,room,bound,stop(True{},i,0n,lo,end,lower,more(i,end,here)),
    detect(+z => Comment(z,lo,end),xs,i,end,42n,opening,v,Nat.is_eq(x,47n),h,{==},r,room,bound,
      q => _ => start(q),
      detect(+z => Comment(z,lo,end),xs,i,end,47n,closing,later,Nat.is_eq(x,42n),h,{==},r,room,bound,
        q => _ => finish(q),next)))

def body_comment(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
                 +i: Nat,+w: Nat,+lo: Nat,+depth: D.Under(1n+w,1n+i),
                 +lower: D.Under(lo,1n+i),+here: D.Under(i,end),
                 +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),
                 start: @q:D.Under(1n+i,end) -> Comment(comment(k,xs,a,end,d,S.word(2n+i),c,S.word(2n+w)),lo,end),
                 finish: @q:D.Under(1n+i,end) -> Comment(comment(k,xs,a,end,d,S.word(2n+i),c,S.word(w)),lo,end),
                 next: Comment(comment(k,xs,a,end,d,S.word(1n+i),c,S.word(1n+w)),lo,end)) ->
  Comment(comment_step(k,xs,a,end,d,c,i,1n+w,add(i,1n),add(i,2n),add(1n+w,1n),decrement(1n+w)),lo,end):
  +r = enough(end,i,more(i,end,here),room)
  +s = enough(i,1n+w,depth,r)
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Comment(comment_step(k,xs,a,end,d,c,i,1n+w,_,add(i,2n),add(1n+w,1n),decrement(1n+w)),lo,end)
  %Equal.sym(S.Value,add(i,2n),S.word(2n+i),two(i,r)) :
    Comment(comment_step(k,xs,a,end,d,c,i,1n+w,S.word(1n+i),_,add(1n+w,1n),decrement(1n+w)),lo,end)
  %Equal.sym(S.Value,add(1n+w,1n),S.word(2n+w),one(1n+w,s)) :
    Comment(comment_step(k,xs,a,end,d,c,i,1n+w,S.word(1n+i),S.word(2n+i),_,decrement(1n+w)),lo,end)
  %Equal.sym(S.Value,decrement(1n+w),S.word(w),down(w,clear(1n+w,s))) :
    Comment(comment_step(k,xs,a,end,d,c,i,1n+w,S.word(1n+i),S.word(2n+i),S.word(2n+w),_),lo,end)
  delimiters(xs,i,lo,end,
    comment(k,xs,a,end,d,S.word(2n+i),c,S.word(2n+w)),
    comment(k,xs,a,end,d,S.word(2n+i),c,S.word(w)),
    comment(k,xs,a,end,d,S.word(1n+i),c,S.word(1n+w)),
    lower,here,bound,room,start,finish,next)

def comment_test(+i: Nat,+n: Nat,+lo: Nat,+end: Nat,+body: S.Value,go: Bool,positive: Bool,
                 on: {test(i,end) == go : Bool},lower: D.Under(lo,1n+i),+upper: D.Under(i,1n+end),+room: Room(end),
                 next: @p:D.Under(i,end) -> Comment(body,lo,end)) ->
  Comment(S.choose(both(S.bit(go),S.bit(positive)),body,stopped(False{},i,n)),lo,end):
  match go positive:
    case True{} True{}: next(active(i,end,enough(end,i,upper,room),room,on))
    case True{} False{}: stop(False{},i,n,lo,end,lower,upper)
    case False{} _: stop(False{},i,n,lo,end,lower,upper)

def done_comment(+i: Nat,+lo: Nat,+end: Nat,+body: S.Value,go: Bool,
                 lower: D.Under(lo,1n+i),upper: D.Under(i,1n+end)) ->
  Comment(S.choose(both(S.bit(go),S.bit(False{})),body,stopped(False{},i,0n)),lo,end):
  match go:
    case True{}: stop(False{},i,0n,lo,end,lower,upper)
    case False{}: stop(False{},i,0n,lo,end,lower,upper)

# One turn at any depth. At depth zero the program still contains
# a decrement to 2^64 - 1, which the kernel must not write out.
def comment_turned(+j: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,+i: Nat,+n: Nat) ->
  {S.choose(both(S.bit(test(i,end)),S.bit(Cmp.is_gt(Z.compare(n,0n)))),
     comment_step(j,xs,a,end,d,c,i,n,add(i,1n),add(i,2n),add(n,1n),decrement(n)),stopped(False{},i,n)) ==
   comment(1n+j,xs,a,end,d,S.word(i),c,S.word(n)) : S.Value}:
  {==}

# A slash-star advances twice for each new level. The depth therefore
# stays below the cursor and its increment cannot overflow.
def comment_scan(k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,+n: Nat,+lo: Nat,
                 +depth: D.Under(n,1n+i),+lower: D.Under(lo,1n+i),+upper: D.Under(i,1n+end),
                 +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),+budget: Fuel(k,i,end)) ->
  Comment(comment(k,xs,a,end,d,S.word(i),c,S.word(n)),lo,end):
  match k:
    case 0n: Empty.absurd(Comment(comment(0n,xs,a,end,d,S.word(i),c,S.word(n)),lo,end),budget)
    case 1n+ +j:
      match n:
        case 0n:
          +step = comment_step(j,xs,a,end,d,c,i,0n,add(i,1n),add(i,2n),add(0n,1n),decrement(0n))
          %comment_turned(j,xs,a,end,d,c,i,0n) : Comment(_,lo,end)
          %Equal.sym(Bool,Cmp.is_gt(Z.compare(0n,0n)),False{},{==}) :
            Comment(S.choose(both(S.bit(test(i,end)),S.bit(_)),step,stopped(False{},i,0n)),lo,end)
          done_comment(i,lo,end,step,
            test(i,end),lower,upper)
        case 1n+ +w:
          +by_two = more(i,1n+i,same(i))
          +second = more(lo,2n+i,more(lo,1n+i,lower))
          %comment_turned(j,xs,a,end,d,c,i,1n+w) : Comment(_,lo,end)
          comment_test(i,1n+w,lo,end,
            comment_step(j,xs,a,end,d,c,i,1n+w,add(i,1n),add(i,2n),add(1n+w,1n),decrement(1n+w)),
            test(i,end),Cmp.is_gt(Z.compare(1n+w,0n)),{==},lower,upper,room,
            +p => body_comment(j,xs,a,end,d,c,i,w,lo,depth,lower,p,bound,room,
              q => comment_scan(j,xs,a,end,d,2n+i,c,2n+w,lo,more(2n+w,2n+i,depth),second,q,bound,room,
                advance(j,i,2n+i,end,p,budget,by_two)),
              q => comment_scan(j,xs,a,end,d,2n+i,c,w,lo,more(w,2n+i,more(w,1n+i,more(w,i,depth))),second,q,bound,room,
                advance(j,i,2n+i,end,p,budget,by_two)),
              comment_scan(j,xs,a,end,d,1n+i,c,1n+w,lo,more(1n+w,1n+i,depth),more(lo,1n+i,lower),p,bound,room,
                advance(j,i,1n+i,end,p,budget,same(i)))))

def failed() -> Answer(invalid()):
  (S.Limit{True{},0n},{==})

def Resume(-next: @+v:S.Value -> S.Value,+i: Nat,+end: Nat) -> Type:
  @+j:Nat -> @go:D.Under(i,j) -> @at:D.Under(j,1n+end) -> Answer(next(S.word(j)))

def continue_at(+v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(v,+j => S.bind(j,+p => next(p)))

def after_line(+v: S.Value,next: @+v:S.Value -> S.Value,+i: Nat,+end: Nat,
               done: Span(v,1n+i,end),resume: Resume(next,i,end)) ->
  Answer(continue_at(v,next)):
  (j,(same,left,right)) = done
  %Equal.sym(S.Value,v,S.word(j),same) : Answer(continue_at(_,next))
  resume(j,left,right)

def after_block(+v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(v,+pair => S.choose(S.first(pair),S.second(pair),
    S.bind(S.first(S.second(pair)),+j => S.bind(S.second(S.second(pair)),+n =>
      S.choose(differs(n,0n),invalid(),next(j))))))

def leave_block(bad: Bool,+j: Nat,+n: Nat,next: @+v:S.Value -> S.Value,rest: Answer(next(S.word(j)))) ->
  Answer(after_block(stopped(bad,j,n),next)):
  match bad:
    case True{}: failed()
    case False{}: decide(Answer,Nat.is_ne(n,0n),invalid(),next(S.word(j)),failed(),rest)

def resume_block(+v: S.Value,next: @+v:S.Value -> S.Value,+i: Nat,+end: Nat,
                 done: Comment(v,1n+i,end),resume: Resume(next,i,end)) ->
  Answer(after_block(v,next)):
  (bad,(j,(n,(same,left,right)))) = done
  +j = j
  %Equal.sym(S.Value,v,stopped(bad,j,n),same) : Answer(after_block(_,next))
  leave_block(bad,j,n,next,resume(j,left,right))

def open_block(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
               next: @+v:S.Value -> S.Value,u: S.Value) -> S.Value:
  S.bind(u,+j => after_block(comment(k,xs,a,end,d,j,c,S.word(1n)),next))

# With a variable budget the scan doesn't take a turn in this comparison.
def opened_block(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+j: Nat,+c: S.Value,
                 -next: @+v:S.Value -> S.Value) ->
  {after_block(comment(k,xs,a,end,d,S.word(j),c,S.word(1n)),next) == open_block(k,xs,a,end,d,i,c,next,S.word(j)) : S.Value}:
  {==}

def skip_block(+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
               next: @+v:S.Value -> S.Value,+room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
               +second: D.Under(1n+i,end),resume: Resume(next,i,end)) ->
  Answer(open_block(1n+S.count(xs),xs,a,end,d,i,c,next,add(i,2n))):
  +size = S.count(xs)
  +r = enough(end,i,more(i,end,first_of_two(i,end,second)),room)
  %Equal.sym(S.Value,add(i,2n),S.word(2n+i),two(i,r)) :
    Answer(open_block(1n+size,xs,a,end,d,i,c,next,_))
  %opened_block(1n+size,xs,a,end,d,i,2n+i,c,next) : Answer(_)
  resume_block(comment(1n+size,xs,a,end,d,S.word(2n+i),c,S.word(1n)),next,i,end,
    comment_scan(1n+size,xs,a,end,d,2n+i,c,1n,1n+i,{==},more(1n+i,2n+i,same(1n+i)),second,
      bound,room,begin(size,2n+i,end,bound)),resume)

def plain_exit(+xs: List<&2,Nat>,+end: Nat,+c: Nat,+j: Nat,order: Cmp,
               next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(either(S.bit(Cmp.is_ge(order)),differs(byte(xs,j),c)),invalid(),S.bind(add(j,1n),next))

def plain_check(+xs: List<&2,Nat>,+end: Nat,+c: Nat,+i: Nat,+j: Nat,
                next: @+v:S.Value -> S.Value,order: Cmp,seen: {Z.compare(j,end) == order : Cmp},
                +room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
                left: D.Under(i,j),at: D.Under(j,2n+end),resume: Resume(next,i,end)) ->
  Answer(plain_exit(xs,end,c,j,order,next)):
  match order:
    case EQ{}: failed()
    case GT{}: failed()
    case LT{}:
      +q = live(j,end,close(j,end,at,room),room,%Equal.sym(Cmp,Z.compare(j,end),LT{},seen) : {Cmp.is_lt(_) == True{} : Bool} {==})
      +r = enough(end,j,more(j,end,q),room)
      +x = Count.element(xs,j)
      %Equal.sym(S.Value,byte(xs,j),S.word(x),inside(xs,j,end,q,bound)) :
        Answer(S.choose(differs(_,c),invalid(),S.bind(add(j,1n),next)))
      %Equal.sym(S.Value,add(j,1n),S.word(1n+j),one(j,r)) :
        Answer(S.choose(differs(S.word(x),c),invalid(),S.bind(_,next)))
      decide(Answer,Nat.is_ne(x,c),invalid(),next(S.word(1n+j)),failed(),resume(1n+j,more(i,j,left),q))

def leave_quote(+xs: List<&2,Nat>,+end: Nat,+c: S.Value,v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(v,+j => S.bind(j,+p =>
    S.choose(either(S.binary(S.SignedGe{},S.Exact{},p,S.word(end)),S.binary(S.Ne{},S.Exact{},at_byte(xs,p),c)),
      invalid(),S.bind(S.calculate(S.Plus{},False{},S.Exact{},p,S.word(1n)),next))))

def resume_quote(+xs: List<&2,Nat>,+end: Nat,+c: Nat,+v: S.Value,next: @+v:S.Value -> S.Value,+i: Nat,
                 room: Room(end),bound: D.Under(end,1n+S.count(xs)),
                 done: Span(v,1n+i,1n+end),resume: Resume(next,i,end)) ->
  Answer(leave_quote(xs,end,S.word(c),v,next)):
  (j,(same,left,right)) = done
  +j = j
  %Equal.sym(S.Value,v,S.word(j),same) : Answer(leave_quote(xs,end,S.word(c),_,next))
  plain_check(xs,end,c,i,j,next,Z.compare(j,end),{==},room,bound,left,right,resume)

def open_quote(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
               next: @+v:S.Value -> S.Value,u: S.Value) -> S.Value:
  S.bind(u,+j => leave_quote(xs,end,c,M.loop0_4(k,program(xs),a,S.word(end),d,j,c),next))

def opened_quote(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+j: Nat,+c: Nat,
                 -next: @+v:S.Value -> S.Value) ->
  {leave_quote(xs,end,S.word(c),quote(k,xs,a,end,d,S.word(j),c),next) ==
   open_quote(k,xs,a,end,d,S.word(c),next,S.word(j)) : S.Value}:
  {==}

def skip_quote(+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: Nat,
               next: @+v:S.Value -> S.Value,+room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
               +here: D.Under(i,end),resume: Resume(next,i,end)) ->
  Answer(open_quote(1n+S.count(xs),xs,a,end,d,S.word(c),next,add(i,1n))):
  +size = S.count(xs)
  +r = enough(end,i,more(i,end,here),room)
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Answer(open_quote(1n+size,xs,a,end,d,S.word(c),next,_))
  %opened_quote(1n+size,xs,a,end,d,1n+i,c,next) : Answer(_)
  resume_quote(xs,end,c,quote(1n+size,xs,a,end,d,S.word(1n+i),c),next,i,room,bound,
    quote_scan(1n+size,xs,a,end,d,1n+i,c,1n+i,same(1n+i),more(i,end,here),bound,room,begin(size,1n+i,end,bound)),
    resume)

def triple_exit(+end: Nat,+u: S.Value,+v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},u,S.word(end)),invalid(),S.bind(v,next))

def triple_end(+end: Nat,+i: Nat,+j: Nat,next: @+v:S.Value -> S.Value,
               order: Cmp,seen: {Z.compare(2n+j,end) == order : Cmp},
               +room: Room(end),+r: Room(j),left: D.Under(i,j),resume: Resume(next,i,end)) ->
  Answer(S.choose(S.bit(Cmp.is_ge(order)),invalid(),next(S.word(3n+j)))):
  match order:
    case EQ{}: failed()
    case GT{}: failed()
    case LT{}:
      +q = live(2n+j,end,smaller(2n+j,r),room,
        %Equal.sym(Cmp,Z.compare(2n+j,end),LT{},seen) : {Cmp.is_lt(_) == True{} : Bool} {==})
      resume(3n+j,more(i,2n+j,more(i,1n+j,more(i,j,left))),q)

def leave_triple(+end: Nat,v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(v,+j => S.bind(j,+p =>
    triple_exit(end,S.calculate(S.Plus{},False{},S.Exact{},p,S.word(2n)),
      S.calculate(S.Plus{},False{},S.Exact{},p,S.word(3n)),next)))

def resume_triple(+end: Nat,+v: S.Value,next: @+v:S.Value -> S.Value,+i: Nat,
                  +room: Room(end),done: Span(v,1n+i,end),resume: Resume(next,i,end)) ->
  Answer(leave_triple(end,v,next)):
  (j,(same,left,right)) = done
  +j = j
  +r = enough(end,j,right,room)
  %Equal.sym(S.Value,v,S.word(j),same) : Answer(leave_triple(end,_,next))
  %Equal.sym(S.Value,add(j,2n),S.word(2n+j),two(j,r)) :
    Answer(triple_exit(end,_,add(j,3n),next))
  %Equal.sym(S.Value,add(j,3n),S.word(3n+j),three(j,r)) :
    Answer(triple_exit(end,S.word(2n+j),_,next))
  triple_end(end,i,j,next,Z.compare(2n+j,end),{==},room,r,left,resume)

def open_triple(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+c: S.Value,
                next: @+v:S.Value -> S.Value,u: S.Value) -> S.Value:
  S.bind(u,+j => leave_triple(end,triple(k,xs,a,end,d,j,c),next))

def opened_triple(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+j: Nat,+c: S.Value,
                  -next: @+v:S.Value -> S.Value) ->
  {leave_triple(end,triple(k,xs,a,end,d,S.word(j),c),next) == open_triple(k,xs,a,end,d,c,next,S.word(j)) : S.Value}:
  {==}

def skip_triple(+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+d: S.Value,+i: Nat,+c: S.Value,
                next: @+v:S.Value -> S.Value,+room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
                +r: Room(i),+third: D.Under(2n+i,end),resume: Resume(next,i,end)) ->
  Answer(open_triple(1n+S.count(xs),xs,a,end,d,c,next,add(i,3n))):
  +size = S.count(xs)
  %Equal.sym(S.Value,add(i,3n),S.word(3n+i),three(i,r)) :
    Answer(open_triple(1n+size,xs,a,end,d,c,next,_))
  %opened_triple(1n+size,xs,a,end,d,3n+i,c,next) : Answer(_)
  resume_triple(end,triple(1n+size,xs,a,end,d,S.word(3n+i),c),next,i,room,
    triple_scan(1n+size,xs,a,end,d,3n+i,c,1n+i,more(1n+i,3n+i,more(1n+i,2n+i,same(1n+i))),third,
      bound,room,begin(size,3n+i,end,bound)),resume)

def starts_three(double: Bool,go: Bool,y: S.Value,z: S.Value) -> S.Value:
  both(guard_pair(double,go,equals(y,34n)),equals(z,34n))

def last_two(y: Bool,z: Bool,+yes: S.Value,+no: S.Value,left: Answer(yes),right: Answer(no)) ->
  Answer(S.choose(both(S.bit(y),S.bit(z)),yes,no)):
  match y:
    case True{}: decide(Answer,z,yes,no,left,right)
    case False{}: right

def detect_three(+xs: List<&2,Nat>,+i: Nat,+end: Nat,+yes: S.Value,+no: S.Value,
                 double: Bool,go: Bool,on: {test(2n+i,end) == go : Bool},
                 r: Room(i),room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
                 left: @q:D.Under(2n+i,end) -> Answer(yes),right: Answer(no)) ->
  Answer(S.choose(starts_three(double,go,byte(xs,1n+i),byte(xs,2n+i)),yes,no)):
  match double go:
    case False{} _: right
    case True{} False{}: right
    case True{} True{}:
      +q = live(2n+i,end,smaller(2n+i,r),room,on)
      +p = first_of_two(1n+i,end,q)
      +y = Count.element(xs,1n+i)
      +z = Count.element(xs,2n+i)
      %Equal.sym(S.Value,byte(xs,1n+i),S.word(y),inside(xs,1n+i,end,p,bound)) :
        Answer(S.choose(starts_three(True{},True{},_,byte(xs,2n+i)),yes,no))
      %Equal.sym(S.Value,byte(xs,2n+i),S.word(z),inside(xs,2n+i,end,q,bound)) :
        Answer(S.choose(starts_three(True{},True{},S.word(y),_),yes,no))
      last_two(Nat.is_eq(y,34n),Nat.is_eq(z,34n),yes,no,left(q),right)

def one_quote(double: Bool,single: Bool,+yes: S.Value,+no: S.Value,left: Answer(yes),right: Answer(no)) ->
  Answer(S.choose(either(S.bit(double),S.bit(single)),yes,no)):
  match double:
    case True{}: left
    case False{}: decide(Answer,single,yes,no,left,right)

# Keep the boundary tests outside the reads. The second and third
# bytes can be out of range when the corresponding tests fail.
def choices(+xs: List<&2,Nat>,+end: Nat,+x: S.Value,+u: S.Value,+v: S.Value,
            opening: S.Value,closing: S.Value,row: S.Value,block: S.Value,
            long: S.Value,short: S.Value,other: S.Value) -> S.Value:
  +y = at_byte(xs,u)
  +z = at_byte(xs,v)
  +first = S.binary(S.SignedLt{},S.Exact{},u,S.word(end))
  +second = S.binary(S.SignedLt{},S.Exact{},v,S.word(end))
  +slash = equals(x,47n)
  +dq = equals(x,34n)
  S.choose(both(equals(x,13n),S.invert(both(first,equals(y,10n)))),invalid(),
    S.choose(equals(x,123n),opening,
      S.choose(equals(x,125n),closing,
        S.choose(both(both(slash,first),equals(y,47n)),row,
          S.choose(both(both(slash,first),equals(y,42n)),block,
            S.choose(both(both(both(dq,second),equals(y,34n)),equals(z,34n)),long,
              S.choose(either(dq,equals(x,39n)),short,other)))))))

def branches(+xs: List<&2,Nat>,+end: Nat,+i: Nat,+x: Nat,
             +opening: S.Value,+closing: S.Value,+row: S.Value,+block: S.Value,
             +long: S.Value,+short: S.Value,+other: S.Value,
             +r: Room(i),+room: Room(end),+bound: D.Under(end,1n+S.count(xs)),
             up: Answer(opening),dn: Answer(closing),
             single: @q:{Nat.is_eq(x,47n) == True{} : Bool} -> Answer(row),
             pair: @p:D.Under(1n+i,end) -> Answer(block),
             three: @p:D.Under(2n+i,end) -> Answer(long),
             plain: Answer(short),next: Answer(other)) ->
  Answer(choices(xs,end,S.word(x),add(i,1n),add(i,2n),opening,closing,row,block,long,short,other)):
  +h = test(1n+i,end)
  +t = test(2n+i,end)
  +y = byte(xs,1n+i)
  +z = byte(xs,2n+i)
  +slash = Nat.is_eq(x,47n)
  +dq = Nat.is_eq(x,34n)
  +sq = Nat.is_eq(x,39n)
  +plain_case = S.choose(either(S.bit(dq),S.bit(sq)),short,other)
  +triple_case = S.choose(starts_three(dq,t,y,z),long,plain_case)
  +block_case = S.choose(guard_pair(slash,h,equals(y,42n)),block,triple_case)
  +line_case = S.choose(guard_pair(slash,h,equals(y,47n)),row,block_case)
  +close_case = S.choose(equals(S.word(x),125n),closing,line_case)
  +open_case = S.choose(equals(S.word(x),123n),opening,close_case)
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Answer(choices(xs,end,S.word(x),_,add(i,2n),opening,closing,row,block,long,short,other))
  %Equal.sym(S.Value,add(i,2n),S.word(2n+i),two(i,r)) :
    Answer(choices(xs,end,S.word(x),S.word(1n+i),_,opening,closing,row,block,long,short,other))
  carriage(Answer,xs,i,end,invalid(),open_case,Nat.is_eq(x,13n),h,{==},r,room,bound,failed(),
    decide(Answer,Nat.is_eq(x,123n),opening,close_case,up,
      decide(Answer,Nat.is_eq(x,125n),closing,line_case,dn,
        detect(Answer,xs,i,end,47n,row,block_case,slash,h,{==},r,room,bound,_ => q => single(q),
          detect(Answer,xs,i,end,42n,block,triple_case,slash,h,{==},r,room,bound,p => _ => pair(p),
            detect_three(xs,i,end,long,plain_case,dq,t,{==},r,room,bound,three,
              one_quote(dq,sq,short,other,plain,next)))))))

def scan(k: Nat,xs: List<&2,Nat>,a: S.Value,end: Nat,d: S.Value,i: S.Value) -> S.Value:
  M.loop0_0(k,program(xs),a,S.word(end),d,i)

def inner(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,u: S.Value) -> S.Value:
  S.bind(u,+d => S.bind(add(i,1n),+j => scan(k,xs,a,end,d,j)))

def outer(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,u: S.Value) -> S.Value:
  S.bind(u,+d => S.choose(equals(d,0n),S.word(i),S.bind(add(i,1n),+j => scan(k,xs,a,end,d,j))))

def Shift(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat) -> Type:
  @+v:Nat -> @ok:D.Under(v,2n+i) -> Answer(scan(k,xs,a,end,S.word(1n+v),S.word(1n+i)))

def deeper(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat,r: Room(i),
           depth: D.Under(w,1n+i),s: Room(1n+w),next: Shift(k,xs,a,end,i)) ->
  Answer(inner(k,xs,a,end,i,add(1n+w,1n))):
  %Equal.sym(S.Value,add(1n+w,1n),S.word(2n+w),one(1n+w,s)) :
    Answer(inner(k,xs,a,end,i,_))
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Answer(S.bind(_,+j => scan(k,xs,a,end,S.word(2n+w),j)))
  next(1n+w,depth)

def shallower(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,w: Nat,r: Room(i),
              depth: D.Under(w,1n+i),next: Shift(k,xs,a,end,i)) ->
  Answer(outer(k,xs,a,end,i,S.word(w))):
  match w:
    case 0n: (S.Word{i},{==})
    case 1n+ +v:
      %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
        Answer(S.bind(_,+j => scan(k,xs,a,end,S.word(1n+v),j)))
      next(v,more(v,1n+i,more(v,i,depth)))

def returning(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat,r: Room(i),
              depth: D.Under(w,1n+i),s: Room(1n+w),next: Shift(k,xs,a,end,i)) ->
  Answer(outer(k,xs,a,end,i,decrement(1n+w))):
  %Equal.sym(S.Value,decrement(1n+w),S.word(w),down(w,clear(1n+w,s))) :
    Answer(outer(k,xs,a,end,i,_))
  shallower(k,xs,a,end,i,w,r,depth,next)

# What one turn does at depth m, where every inner scan has the budget n.
def actions(+n: Nat,+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+m: Nat,+c: S.Value) -> S.Value:
  choices(xs,end,c,add(i,1n),add(i,2n),
    inner(k,xs,a,end,i,add(m,1n)),outer(k,xs,a,end,i,decrement(m)),
    continue_at(line(n,xs,a,end,S.word(m),S.word(i),c),+p => scan(k,xs,a,end,S.word(m),p)),
    open_block(n,xs,a,end,S.word(m),i,c,+p => scan(k,xs,a,end,S.word(m),p),add(i,2n)),
    open_triple(n,xs,a,end,S.word(m),c,+p => scan(k,xs,a,end,S.word(m),p),add(i,3n)),
    open_quote(n,xs,a,end,S.word(m),c,+p => scan(k,xs,a,end,S.word(m),p),add(i,1n)),
    S.bind(add(i,1n),+p => scan(k,xs,a,end,S.word(m),p)))

def acted(+n: Nat,+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+m: Nat,+c: S.Value) ->
  {choices(xs,end,c,add(i,1n),add(i,2n),
    inner(k,xs,a,end,i,add(m,1n)),outer(k,xs,a,end,i,decrement(m)),
    continue_at(line(n,xs,a,end,S.word(m),S.word(i),c),+p => scan(k,xs,a,end,S.word(m),p)),
    open_block(n,xs,a,end,S.word(m),i,c,+p => scan(k,xs,a,end,S.word(m),p),add(i,2n)),
    open_triple(n,xs,a,end,S.word(m),c,+p => scan(k,xs,a,end,S.word(m),p),add(i,3n)),
    open_quote(n,xs,a,end,S.word(m),c,+p => scan(k,xs,a,end,S.word(m),p),add(i,1n)),
    S.bind(add(i,1n),+p => scan(k,xs,a,end,S.word(m),p))) ==
   actions(n,k,xs,a,end,i,m,c) : S.Value}:
  {==}

def SameDepth(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat) -> Type:
  Resume(+p => scan(k,xs,a,end,S.word(1n+w),p),i,end)

def forward(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+d: S.Value,r: Room(i),
            next: Answer(scan(k,xs,a,end,d,S.word(1n+i)))) ->
  Answer(S.bind(add(i,1n),+p => scan(k,xs,a,end,d,p))):
  %Equal.sym(S.Value,add(i,1n),S.word(1n+i),one(i,r)) :
    Answer(S.bind(_,+p => scan(k,xs,a,end,d,p)))
  next

def byte_case(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat,
              +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),
              +depth: D.Under(w,1n+i),+here: D.Under(i,end),
              up: Shift(k,xs,a,end,i),dn: Shift(k,xs,a,end,i),
              row: SameDepth(k,xs,a,end,i,w),block: SameDepth(k,xs,a,end,i,w),
              long: SameDepth(k,xs,a,end,i,w),short: SameDepth(k,xs,a,end,i,w),
              next: Answer(scan(k,xs,a,end,S.word(1n+w),S.word(1n+i)))) ->
  Answer(actions(1n+S.count(xs),k,xs,a,end,i,1n+w,S.word(Count.element(xs,i)))):
  +x = Count.element(xs,i)
  +c = S.word(x)
  +d = S.word(1n+w)
  +r = enough(end,i,more(i,end,here),room)
  +s = enough(end,1n+w,until(w,i,end,depth,here),room)
  %acted(1n+S.count(xs),k,xs,a,end,i,1n+w,c) : Answer(_)
  branches(xs,end,i,x,
    inner(k,xs,a,end,i,add(1n+w,1n)),outer(k,xs,a,end,i,decrement(1n+w)),
    continue_at(line(1n+S.count(xs),xs,a,end,d,S.word(i),c),+p => scan(k,xs,a,end,d,p)),
    open_block(1n+S.count(xs),xs,a,end,d,i,c,+p => scan(k,xs,a,end,d,p),add(i,2n)),
    open_triple(1n+S.count(xs),xs,a,end,d,c,+p => scan(k,xs,a,end,d,p),add(i,3n)),
    open_quote(1n+S.count(xs),xs,a,end,d,c,+p => scan(k,xs,a,end,d,p),add(i,1n)),
    S.bind(add(i,1n),+p => scan(k,xs,a,end,d,p)),
    r,room,bound,
    deeper(k,xs,a,end,i,w,r,depth,s,up),returning(k,xs,a,end,i,w,r,depth,s,dn),
    slash => after_line(line(1n+S.count(xs),xs,a,end,d,S.word(i),c),+p => scan(k,xs,a,end,d,p),i,end,
      line_entry(xs,a,end,d,i,c,room,bound,here,slash),row),
    q => skip_block(xs,a,end,d,i,c,+p => scan(k,xs,a,end,d,p),room,bound,q,block),
    q => skip_triple(xs,a,end,d,i,c,+p => scan(k,xs,a,end,d,p),room,bound,r,q,long),
    skip_quote(xs,a,end,d,i,x,+p => scan(k,xs,a,end,d,p),room,bound,here,short),
    forward(k,xs,a,end,i,d,r,next))

def chosen(+x: S.Value,+y: S.Value) -> {x == S.choose(S.bit(True{}),x,y) : S.Value}:
  {==}

def continued(+x: Nat,-next: @+v:S.Value -> S.Value) -> {next(S.word(x)) == S.bind(S.word(x),next) : S.Value}:
  {==}

def scan_test(+k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat,
              run: Bool,on: {test(i,end) == run : Bool},
              +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),upper: D.Under(i,1n+end),
              next: @p:D.Under(i,end) -> Answer(actions(1n+S.count(xs),k,xs,a,end,i,1n+w,S.word(Count.element(xs,i))))) ->
  Answer(S.choose(S.bit(run),S.bind(byte(xs,i),+c => actions(1n+S.count(xs),k,xs,a,end,i,1n+w,c)),invalid())):
  match run:
    case False{}: failed()
    case True{}:
      +p = active(i,end,enough(end,i,upper,room),room,on)
      +x = Count.element(xs,i)
      %chosen(S.bind(byte(xs,i),+c => actions(1n+S.count(xs),k,xs,a,end,i,1n+w,c)),invalid()) : Answer(_)
      %Equal.sym(S.Value,byte(xs,i),S.word(x),inside(xs,i,end,p,bound)) :
        Answer(S.bind(_,+c => actions(1n+S.count(xs),k,xs,a,end,i,1n+w,c)))
      %continued(x,+c => actions(1n+S.count(xs),k,xs,a,end,i,1n+w,c)) : Answer(_)
      next(p)

def turned(+j: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+m: Nat) ->
  {S.choose(S.bit(test(i,end)),S.bind(byte(xs,i),+c => actions(1n+S.count(xs),j,xs,a,end,i,m,c)),invalid()) ==
   scan(1n+j,xs,a,end,S.word(m),S.word(i)) : S.Value}:
  {==}

# There is one unmatched opening brace at entry. The number of
# additional braces w cannot exceed the number of bytes traversed.
# Each inner scan returns at a later cursor or ends the search.
def scan_safe(k: Nat,+xs: List<&2,Nat>,+a: S.Value,+end: Nat,+i: Nat,+w: Nat,
              +bound: D.Under(end,1n+S.count(xs)),+room: Room(end),upper: D.Under(i,1n+end),
              +depth: D.Under(w,1n+i),+budget: Fuel(k,i,end)) ->
  Answer(scan(k,xs,a,end,S.word(1n+w),S.word(i))):
  match k:
    case 0n: Empty.absurd(Answer(scan(0n,xs,a,end,S.word(1n+w),S.word(i))),budget)
    case 1n+ +j:
      %turned(j,xs,a,end,i,1n+w) : Answer(_)
      scan_test(j,xs,a,end,i,w,test(i,end),{==},bound,room,upper,
        +p => byte_case(j,xs,a,end,i,w,bound,room,depth,p,
          +v => ok => scan_safe(j,xs,a,end,1n+i,v,bound,room,p,ok,
              advance(j,i,1n+i,end,p,budget,same(i))),
          +v => ok => scan_safe(j,xs,a,end,1n+i,v,bound,room,p,ok,
              advance(j,i,1n+i,end,p,budget,same(i))),
          +t => +go => at => scan_safe(j,xs,a,end,t,w,bound,room,at,more(w,t,until(w,i,t,depth,go)),
              advance(j,i,t,end,p,budget,go)),
          +t => +go => at => scan_safe(j,xs,a,end,t,w,bound,room,at,more(w,t,until(w,i,t,depth,go)),
              advance(j,i,t,end,p,budget,go)),
          +t => +go => at => scan_safe(j,xs,a,end,t,w,bound,room,at,more(w,t,until(w,i,t,depth,go)),
              advance(j,i,t,end,p,budget,go)),
          +t => +go => at => scan_safe(j,xs,a,end,t,w,bound,room,at,more(w,t,until(w,i,t,depth,go)),
              advance(j,i,t,end,p,budget,go)),
          scan_safe(j,xs,a,end,1n+i,w,bound,room,p,more(w,1n+i,depth),
            advance(j,i,1n+i,end,p,budget,same(i)))))

def margin(+end: Nat,nonnegative: {Cmp.is_ge(Z.compare(end,0n)) == True{} : Bool},
           safe: {S.safe(S.Plus{},63n,end,3n) == True{} : Bool}) -> Room(end):
  %A.swap(end,3n) : N.Clear(63n,_)
  B.low(Z.high(63n,Nat.add(end,3n)),
    %B.room(63n,end,2n,Count.sign(end,nonnegative),{==}) : {_ == True{} : Bool}
    safe)

def split(-P: Type,b: Bool,+v: S.Value,ok: {both(S.bit(b),v) == S.bit(True{}) : S.Value},
          next: {b == True{} : Bool} -> {v == S.bit(True{}) : S.Value} -> P) -> P:
  match b:
    case True{}: next({==},ok)
    case False{}: Empty.absurd(P,B.absurd(ok))

def facts(+xs: List<&2,Nat>,+i: Nat,+n: Nat,order: {Nat.is_le(i,n) == True{} : Bool},
          length: {Nat.is_le(n,S.count(xs)) == True{} : Bool},
          last: {Cmp.is_ge(Z.compare(n,0n)) == True{} : Bool} & {S.safe(S.Plus{},63n,n,3n) == True{} : Bool}) ->
  Answer(scan(1n+S.count(xs),xs,S.word(i),n,S.word(1n),S.word(i))):
  (valid,fit) = last
  +size = S.count(xs)
  +bound = R.smaller(n,1n+size,F.most(n,size,length))
  scan_safe(1n+size,xs,S.word(i),n,i,0n,bound,margin(n,valid,fit),
    R.smaller(i,1n+n,F.most(i,n,order)),{==},begin(size,i,n,bound))

def proved(+xs: List<&2,Nat>,+start: Nat,+end: Nat,
           ok: {G.eval(Requires.entry(),C.inputs(xs,start,end),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Answer(M.run(xs,start,end)):
  +i = S.bits64(start)
  +n = S.bits64(end)
  +size = S.count(xs)
  +positive = Cmp.is_ge(Z.compare(n,0n))
  +safe = S.safe(S.Plus{},63n,n,3n)
  +last = both(S.bit(positive),S.bit(safe))
  split(Answer(M.run(xs,start,end)),Nat.is_le(i,n),both(S.bit(Nat.is_le(n,size)),last),ok,order => rest =>
    split(Answer(M.run(xs,start,end)),Nat.is_le(n,size),last,rest,length => guard =>
      facts(xs,i,n,order,length,B.both(positive,safe,guard))))

def translation(+xs: List<&2,Nat>,+start: Nat,+end: Nat) ->
  {M.run(xs,start,end) == G.eval(C.tree(),C.inputs(xs,start,end),S.Exact{}) : S.Value}:
  Agreement.translation(xs,start,end)

def L.defined(xs,start,end,ok):
  proved(xs,start,end,ok)

def Safety.total(xs,start,end,ok):
  L.defined(xs,start,end,ok)

def Safety.satisfiable():
  ([125n],(0n,(1n,{==})))
