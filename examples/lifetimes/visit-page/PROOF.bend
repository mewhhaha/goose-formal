import Base
import ./Safety.bend as Safety
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./RootKeys.bend as K
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as Groups

def Rows() -> Data: List<&2,List<&2,Nat>>

# Factor the short-circuit checks. A successful resize has a safe
# addition, a result in u32 and room for the first new index.
def safe(x: Nat, n: Nat) -> Bool:
  S.safe(S.Plus{},63n,x,n)

def plus(+x: Nat, +n: Nat) -> S.Value:
  S.checked(safe(x,n),S.sum(64n,x,n))

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def less(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Lt{},S.Exact{},a,b)

def fits(+x: Nat, +n: Nat) -> S.Value:
  +t = plus(x,n)
  both(S.bit(safe(x,n)),both(less(t,S.power(32n)),less(S.word(x),t)))

def Fits(+x: Nat, +n: Nat) -> Type:
  {safe(x,n) == True{} : Bool} & ({Z.high(32n,S.sum(64n,x,n)) == False{} : Bool} &
    {Nat.is_lt(x,S.sum(64n,x,n)) == True{} : Bool})

def access(+x: Nat, +o: Nat, end: S.Value) -> S.Value:
  both(S.bit(safe(x,o)),less(plus(x,o),end))

def Access(+x: Nat, +o: Nat, end: Nat) -> Type:
  {safe(x,o) == True{} : Bool} & {Nat.is_lt(S.sum(64n,x,o),end) == True{} : Bool}

def fresh(+n: Nat, +o: Nat) -> S.Value:
  both(S.bit(K.fit(n)),both(fits(n,1024n),access(n,o,plus(n,1024n))))

def Fresh(+n: Nat, +o: Nat) -> Type:
  {K.fit(n) == True{} : Bool} & (Fits(n,1024n) & Access(n,o,S.sum(64n,n,1024n)))

def head(+b: Bool, +v: S.Value, ok: {both(S.bit(b),v) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  Pair.fst({b == True{} : Bool},{v == S.bit(True{}) : S.Value},K.split(b,v,ok))

def tail(+b: Bool, +v: S.Value, ok: {both(S.bit(b),v) == S.bit(True{}) : S.Value}) -> {v == S.bit(True{}) : S.Value}:
  Pair.snd({b == True{} : Bool},{v == S.bit(True{}) : S.Value},K.split(b,v,ok))

def smaller(+small: Bool, +more: Bool, +v: S.Value,
            ok: {both(both(S.bit(small),S.bit(more)),v) == S.bit(True{}) : S.Value}) ->
  {small == True{} : Bool} & ({more == True{} : Bool} & {v == S.bit(True{}) : S.Value}):
  match small:
    case True{}: ({==},K.split(more,v,ok))
    case False{}:
      Empty.absurd({False{} == True{} : Bool} & ({more == True{} : Bool} & {v == S.bit(True{}) : S.Value}),E.conflict(K.holds(False{},ok)))

def limit(+a: Bool, +t: Nat, +x: Nat) -> S.Value:
  +n = S.checked(a,t)
  both(S.bit(a),both(less(n,S.power(32n)),less(S.word(x),n)))

def Limited(+a: Bool, +t: Nat, +x: Nat, +v: S.Value) -> Type:
  {a == True{} : Bool} & ({Z.high(32n,t) == False{} : Bool} &
    ({Nat.is_lt(x,t) == True{} : Bool} & {v == S.bit(True{}) : S.Value}))

def bound(+small: Bool, +more: Bool, +v: S.Value,
          p: {Bool.not(small) == True{} : Bool} & ({more == True{} : Bool} & {v == S.bit(True{}) : S.Value})) ->
  {small == False{} : Bool} & ({more == True{} : Bool} & {v == S.bit(True{}) : S.Value}):
  (s,b) = p
  (K.opened(small,s),b)

def limited(+a: Bool, +t: Nat, +x: Nat, +v: S.Value,
            ok: {both(limit(a,t,x),v) == S.bit(True{}) : S.Value}) -> Limited(a,t,x,v):
  match a:
    case False{}: Empty.absurd(Limited(False{},t,x,v),E.conflict(K.holds(False{},ok)))
    case True{}:
      ({==},bound(Z.high(32n,t),Nat.is_lt(x,t),v,
        smaller(Bool.not(Z.high(32n,t)),Nat.is_lt(x,t),v,ok)))

def accessed(+x: Nat, +o: Nat, +end: Nat,
             +ok: {access(x,o,S.word(end)) == S.bit(True{}) : S.Value}) -> Access(x,o,end):
  +v = less(plus(x,o),S.word(end))
  +sure = head(safe(x,o),v,ok)
  (sure,K.holds(Nat.is_lt(S.sum(64n,x,o),end),
    %sure : {less(S.checked(_,S.sum(64n,x,o)),S.word(end)) == S.bit(True{}) : S.Value}
      tail(safe(x,o),v,ok)))

def space(+n: Nat, +o: Nat, +fit: {K.fit(n) == True{} : Bool},
          p: Limited(safe(n,1024n),S.sum(64n,n,1024n),n,access(n,o,plus(n,1024n)))) -> Fresh(n,o):
  (sure,bounds) = p
  (small,more) = bounds
  (room,last) = more
  +sure = sure
  (fit,((sure,(small,room)),accessed(n,o,S.sum(64n,n,1024n),
    %sure : {access(n,o,S.checked(_,S.sum(64n,n,1024n))) == S.bit(True{}) : S.Value}
      last)))

def fresh_ok(+n: Nat, +o: Nat, +ok: {fresh(n,o) == S.bit(True{}) : S.Value}) -> Fresh(n,o):
  +v = access(n,o,plus(n,1024n))
  +p = both(fits(n,1024n),v)
  space(n,o,head(K.fit(n),p,ok),limited(safe(n,1024n),S.sum(64n,n,1024n),n,v,tail(K.fit(n),p,ok)))

# In the common tail the same checked index is used first to read
# the generation and then, only on a mismatch, to write it.
def answer(flag: Bool, state: S.Value) -> S.Value:
  S.apply(~S.pair,S.bit(flag),state)

def cell(+state: S.Value, key: Nat, i: S.Value) -> S.Value:
  S.apply(~S.column,S.member(state,key),S.apply(~S.pair,i,S.word(0n)))

def write(+state: S.Value, +key: Nat, i: S.Value, v: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(state,key),S.apply(~S.pair,i,S.apply(~S.pair,S.word(0n),v))),state,key)

def mark(state: S.Value, i: S.Value) -> S.Value:
  +state = state
  S.chain(i,+at => S.chain(S.member(state,15n),+cur =>
    S.choose(S.binary(S.Eq{},S.Exact{},cell(state,14n,at),cur),
      answer(False{},state),S.chain(write(state,14n,at,cur),+next => answer(True{},next)))))

def marked(+seen: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +i: Nat) ->
  {S.choose(S.bit(seen),answer(False{},S.Good{L.record(xs,ys,cur)}),
     answer(True{},S.Good{L.record(xs,S.replaced(ys,i,0n,cur),cur)})) ==
   S.Good{S.Pair{S.Bit{Bool.not(seen)},L.record(xs,Bool.pick(Rows(),seen,ys,S.replaced(ys,i,0n,cur)),cur)}} : S.Value}:
  match seen:
    case True{}: {==}
    case False{}: {==}

def commit(+state: S.Value, table: S.Value) -> S.Value:
  S.chain(S.update(table,state,14n),+next => answer(True{},next))

def visited(+xs: Rows(), +ys: Rows(), +cur: Nat, +i: Nat,
            +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {mark(S.Good{L.record(xs,ys,cur)},S.word(i)) == S.Good{L.mark(xs,ys,cur,i)} : S.Value}:
  +state : S.Value = S.Good{L.record(xs,ys,cur)}
  +value = S.cell(S.row_at(ys,i),0n)
  +out : S.Value = S.Good{L.mark(xs,ys,cur,i)}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {S.choose(S.binary(S.Eq{},S.Exact{},S.within(_,S.word(value)),S.word(cur)),
      answer(False{},state),commit(state,S.set_row(ys,i,0n,cur))) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,i,0n,cur),S.table(S.replaced(ys,i,0n,cur)),Links.allowed(ys,i,0n,cur,ok)) :
    {S.choose(S.bit(Nat.is_eq(value,cur)),answer(False{},state),commit(state,_)) == out : S.Value}
    marked(Nat.is_eq(value,cur),xs,ys,cur,i)

def visit(+xs: Rows(), +ys: Rows(), +cur: Nat, +x: Nat, +o: Nat, +end: Nat,
          count: {S.rows(ys) == end : Nat}, ok: Access(x,o,end)) ->
  {mark(S.Good{L.record(xs,ys,cur)},plus(x,o)) == S.Good{L.mark(xs,ys,cur,S.sum(64n,x,o))} : S.Value}:
  (sure,room) = ok
  +i = S.sum(64n,x,o)
  %Equal.sym(Bool,safe(x,o),True{},sure) :
    {mark(S.Good{L.record(xs,ys,cur)},S.checked(_,i)) == S.Good{L.mark(xs,ys,cur,i)} : S.Value}
    visited(xs,ys,cur,i,%Equal.sym(Nat,S.rows(ys),end,count) : {Nat.is_lt(i,_) == True{} : Bool} room)

def resized(+state: S.Value, +key: Nat, t: S.Value, fill: S.Cell) -> S.Value:
  S.update(S.apply(~S.fit,S.member(state,key),S.apply(~S.pair,t,S.Good{S.PendingRow{[fill]}})),state,key)

def linked(state: S.Value, b: Nat, cast: S.Value, i: S.Value) -> S.Value:
  S.chain(state,+next => S.chain(write(next,13n,S.word(b),cast),+done => mark(done,i)))

def allocated(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat) -> S.Value:
  +n = S.rows(ys)
  linked(resized(S.Good{L.record(xs,ys,cur)},14n,plus(n,1024n),S.Scalar{0n}),
    b,S.cast32(S.Exact{},S.word(n)),plus(n,o))

# The old generation count is both the start of the new page and
# the signed i32 written into the directory.
def first(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat, hit: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool},
          ok: Fresh(S.rows(ys),o)) ->
  {allocated(xs,ys,cur,b,o) == S.Good{L.first(xs,ys,cur,b,o)} : S.Value}:
  (fit,both) = ok
  (fits,at) = both
  (sure,bounds) = fits
  (small,more) = bounds
  +more : {Nat.is_lt(S.rows(ys),S.sum(64n,S.rows(ys),1024n)) == True{} : Bool} = more
  +n = S.rows(ys)
  +v = B.low(32n,n)
  +t = S.sum(64n,n,1024n)
  +i = plus(n,o)
  +old : S.Value = S.Good{L.record(xs,ys,cur)}
  +gens = E.zero_rows(ys,t)
  +next : S.Value = S.Good{L.record(xs,gens,cur)}
  +out : S.Value = S.Good{L.first(xs,ys,cur,b,o)}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(n)),S.word(v),K.cast(n,fit)) :
    {linked(resized(old,14n,plus(n,1024n),S.Scalar{0n}),b,_,i) == out : S.Value}
  %Equal.sym(Bool,safe(n,1024n),True{},sure) :
    {linked(resized(old,14n,S.checked(_,t),S.Scalar{0n}),b,S.word(v),i) == out : S.Value}
  %Equal.sym(S.Value,S.fit_rows(ys,t,E.zero()),S.table(gens),E.fit_zero(ys,t,small,more)) :
    {linked(S.update(_,old,14n),b,S.word(v),i) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,b,0n,v),S.table(S.replaced(xs,b,0n,v)),Links.allowed(xs,b,0n,v,hit)) :
    {S.chain(S.update(_,next,13n),+done => mark(done,i)) == out : S.Value}
    visit(S.replaced(xs,b,0n,v),gens,cur,n,o,t,T.size(E.zero(),ys,t,more),at)

def missing(x: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},x,S.word(0n))

def base(+xs: Rows(), +b: Nat) -> S.Value:
  S.widen32(S.within(Nat.is_lt(b,S.rows(xs)),S.word(S.cell(S.row_at(xs,b),0n))))

# Once the key exists, its sign chooses a new or an existing page.
def resolve(+state: S.Value, +b: Nat, +o: Nat) -> S.Value:
  S.chain(S.widen32(cell(state,13n,S.word(b))),+p =>
    S.choose(missing(p),S.chain(S.length(S.member(state,14n)),+n =>
      linked(resized(state,14n,S.calculate(S.Plus{},False{},S.Exact{},n,S.word(1024n)),S.Scalar{0n}),
        b,S.cast32(S.Exact{},n),S.calculate(S.Plus{},False{},S.Exact{},n,S.word(o)))),
      mark(state,S.calculate(S.Plus{},False{},S.Exact{},p,S.word(o)))))

def page(+needs: S.Value, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat) -> S.Value:
  S.choose(needs,allocated(xs,ys,cur,b,o),
    mark(S.Good{L.record(xs,ys,cur)},plus(L.base(xs,b),o)))

def read(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat,
         hit: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}) ->
  {resolve(S.Good{L.record(xs,ys,cur)},b,o) == page(missing(S.word(L.base(xs,b))),xs,ys,cur,b,o) : S.Value}:
  +state : S.Value = S.Good{L.record(xs,ys,cur)}
  %Equal.sym(Bool,Nat.is_lt(b,S.rows(xs)),True{},hit) :
    {S.chain(S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,b),0n)))),+p =>
      S.choose(missing(p),allocated(xs,ys,cur,b,o),
        mark(state,S.calculate(S.Plus{},False{},S.Exact{},p,S.word(o))))) ==
      page(missing(S.word(L.base(xs,b))),xs,ys,cur,b,o) : S.Value}
    {==}

def use(+v: S.Value, +o: Nat, +n: Nat) -> S.Value:
  both(S.calculate(S.Plus{},True{},S.Exact{},v,S.word(o)),
    less(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(o)),S.word(n)))

def chosen(+needs: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat,
           hit: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool},
           ok: {S.choose(S.bit(needs),fresh(S.rows(ys),o),use(S.word(L.base(xs,b)),o,S.rows(ys))) == S.bit(True{}) : S.Value}) ->
  {page(S.bit(needs),xs,ys,cur,b,o) == S.Good{L.select(needs,xs,ys,cur,b,o)} : S.Value}:
  match needs:
    case True{}: first(xs,ys,cur,b,o,hit,fresh_ok(S.rows(ys),o,ok))
    case False{}: visit(xs,ys,cur,L.base(xs,b),o,S.rows(ys),{==},accessed(L.base(xs,b),o,S.rows(ys),ok))

# Reading a newly allocated directory slot always selects the branch
# that installs a page. Keep all-ones words delayed under a variable.
def negative(+v: Nat, high: {Z.high(31n,v) == True{} : Bool}) ->
  {Cmp.is_lt(Z.compare(B.extend(31n,32n,v),0n)) == True{} : Bool}:
  +x = B.extend(31n,32n,v)
  %Equal.sym(Bool,Z.high(63n,x),Z.high(31n,v),A.extension_sign(31n,32n,v)) :
    {Cmp.is_lt(Z.order(_,False{},x,0n)) == True{} : Bool}
  %Equal.sym(Bool,Z.high(31n,v),True{},high) :
    {Cmp.is_lt(Z.order(_,False{},x,0n)) == True{} : Bool}
    {==}

def fill_high(+k: Nat, +xs: Rows(), +b: Nat, +t: Nat, past: {Nat.is_lt(b,S.rows(xs)) == False{} : Bool},
              room: {Nat.is_lt(b,t) == True{} : Bool}) ->
  {Z.high(k,S.cell(S.row_at(E.filled_rows(S.Ones{1n+k},xs,t),b),0n)) == True{} : Bool}:
  +row = S.row_at(E.filled_rows(S.Ones{1n+k},xs,t),b)
  %Equal.sym(List<&2,Nat>,row,S.materialize([S.Ones{1n+k}]),T.suffix(xs,b,t,[S.Ones{1n+k}],past,room)) :
    {Z.high(k,S.cell(_,0n)) == True{} : Bool}
    Groups.highest(k)

def absent(+xs: Rows(), +b: Nat, +t: Nat, past: {Nat.is_lt(b,S.rows(xs)) == False{} : Bool},
           room: {Nat.is_lt(b,t) == True{} : Bool}) ->
  {Cmp.is_lt(Z.compare(L.base(E.filled_rows(S.Ones{32n},xs,t),b),0n)) == True{} : Bool}:
  +row = S.row_at(E.filled_rows(S.Ones{32n},xs,t),b)
  negative(S.cell(row,0n),fill_high(31n,xs,b,t,past,room))

def enlarged(+state: S.Value, b: Nat, o: Nat) -> S.Value:
  S.chain(state,+next => resolve(next,b,o))

def extended(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat, +t: Nat,
             +past: {Nat.is_lt(b,S.rows(xs)) == False{} : Bool},
             +room: {Nat.is_lt(b,t) == True{} : Bool}, count: {S.rows(E.filled_rows(S.Ones{32n},xs,t)) == t : Nat},
             ok: {fresh(S.rows(ys),o) == S.bit(True{}) : S.Value}) ->
  {resolve(S.Good{L.record(E.filled_rows(S.Ones{32n},xs,t),ys,cur)},b,o) ==
    S.Good{L.first(E.filled_rows(S.Ones{32n},xs,t),ys,cur,b,o)} : S.Value}:
  +ks = E.filled_rows(S.Ones{32n},xs,t)
  +out : S.Value = S.Good{L.first(ks,ys,cur,b,o)}
  +hit : {Nat.is_lt(b,S.rows(ks)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(ks),t,count) : {Nat.is_lt(b,_) == True{} : Bool}
      room
  %Equal.sym(S.Value,resolve(S.Good{L.record(ks,ys,cur)},b,o),
      page(missing(S.word(L.base(ks,b))),ks,ys,cur,b,o),read(ks,ys,cur,b,o,hit)) : {_ == out : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(L.base(ks,b),0n)),True{},absent(xs,b,t,past,room)) :
    {page(S.bit(_),ks,ys,cur,b,o) == out : S.Value}
    first(ks,ys,cur,b,o,hit,fresh_ok(S.rows(ys),o,ok))

# The old directory ended at or before b, and the checked resize
# request includes b. It must strictly increase the old length.
def longer(n: Nat, b: Nat, t: Nat,
           past: {Nat.is_lt(b,n) == False{} : Bool}, here: {Nat.is_lt(b,t) == True{} : Bool}) ->
  {Nat.is_lt(n,t) == True{} : Bool}:
  match n b t:
    case m 0n 0n: Empty.absurd({Nat.is_lt(m,0n) == True{} : Bool},E.conflict(here))
    case m 1n+w 0n: Empty.absurd({Nat.is_lt(m,0n) == True{} : Bool},E.conflict(here))
    case 0n _ 1n+c: {==}
    case 1n+a 0n 1n+c: Empty.absurd({Nat.is_lt(a,c) == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},past)))
    case 1n+a 1n+j 1n+c: longer(a,j,c,past,here)

def run(grow: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat) -> S.Value:
  +old : S.Value = S.Good{L.record(xs,ys,cur)}
  enlarged(S.choose(S.bit(grow),S.chain(resized(old,13n,plus(b,64n),S.Ones{32n}),+v => v),old),b,o)

def grown(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat, +past: {Nat.is_lt(b,S.rows(xs)) == False{} : Bool},
          ok: Limited(safe(b,64n),S.sum(64n,b,64n),b,fresh(S.rows(ys),o))) ->
  {run(True{},xs,ys,cur,b,o) == S.Good{L.result(True{},xs,ys,cur,b,o)} : S.Value}:
  (sure,bounds) = ok
  (small,more) = bounds
  (here,rest) = more
  +t = S.sum(64n,b,64n)
  +here : {Nat.is_lt(b,t) == True{} : Bool} = here
  +larger = longer(S.rows(xs),b,t,past,here)
  +ks = E.filled_rows(S.Ones{32n},xs,t)
  +old : S.Value = S.Good{L.record(xs,ys,cur)}
  +out : S.Value = S.Good{L.result(True{},xs,ys,cur,b,o)}
  %Equal.sym(Bool,safe(b,64n),True{},sure) :
    {enlarged(S.chain(resized(old,13n,S.checked(_,t),S.Ones{32n}),+v => v),b,o) == out : S.Value}
  %Equal.sym(S.Value,S.fit_rows(xs,t,T.minus()),S.table(ks),E.fit_one(S.Ones{32n},xs,t,small,larger)) :
    {enlarged(S.chain(S.update(_,old,13n),+v => v),b,o) == out : S.Value}
    extended(xs,ys,cur,b,o,t,past,here,T.size(T.minus(),xs,t,larger),rest)

def start(+past: Bool, +a: S.Value, +b: S.Value, ok: {both(both(S.bit(Bool.not(past)),a),b) == S.bit(True{}) : S.Value}) ->
  {past == False{} : Bool} & {both(a,b) == S.bit(True{}) : S.Value}:
  match past:
    case False{}: ({==},ok)
    case True{}:
      Empty.absurd({True{} == False{} : Bool} & {both(a,b) == S.bit(True{}) : S.Value},E.conflict(K.holds(False{},ok)))

def begin(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat,
          ok: {Nat.is_lt(b,S.rows(xs)) == False{} : Bool} & {both(fits(b,64n),fresh(S.rows(ys),o)) == S.bit(True{}) : S.Value}) ->
  {run(True{},xs,ys,cur,b,o) == S.Good{L.result(True{},xs,ys,cur,b,o)} : S.Value}:
  (past,rest) = ok
  grown(xs,ys,cur,b,o,past,limited(safe(b,64n),S.sum(64n,b,64n),b,fresh(S.rows(ys),o),rest))

# Short-circuit the read of the OLD key on the extension path.
def gate(+grow: Bool, +v: S.Value, +n: Nat, +o: Nat) -> S.Value:
  S.choose(S.choose(S.bit(grow),S.bit(True{}),missing(v)),fresh(n,o),use(v,o,n))

def entry(+grow: Bool, +xs: Rows(), +ys: Rows(), +b: Nat, +o: Nat) -> S.Value:
  +hit = Nat.is_lt(b,S.rows(xs))
  both(S.choose(S.bit(grow),both(S.bit(Bool.not(hit)),fits(b,64n)),S.bit(hit)),gate(grow,base(xs,b),S.rows(ys),o))

def present(+xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat,
            ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool} & {gate(False{},base(xs,b),S.rows(ys),o) == S.bit(True{}) : S.Value}) ->
  {run(False{},xs,ys,cur,b,o) == S.Good{L.result(False{},xs,ys,cur,b,o)} : S.Value}:
  (hit,rest) = ok
  +hit = hit
  +p = L.base(xs,b)
  %Equal.sym(S.Value,run(False{},xs,ys,cur,b,o),page(missing(S.word(p)),xs,ys,cur,b,o),read(xs,ys,cur,b,o,hit)) :
    {_ == S.Good{L.result(False{},xs,ys,cur,b,o)} : S.Value}
    chosen(Cmp.is_lt(Z.compare(p,0n)),xs,ys,cur,b,o,hit,
      %hit : {gate(False{},S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,b),0n)))),S.rows(ys),o) == S.bit(True{}) : S.Value}
        rest)

def correct(+grow: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat,
            ok: {entry(grow,xs,ys,b,o) == S.bit(True{}) : S.Value}) ->
  {run(grow,xs,ys,cur,b,o) == S.Good{L.result(grow,xs,ys,cur,b,o)} : S.Value}:
  match grow:
    case True{}:
      begin(xs,ys,cur,b,o,start(Nat.is_lt(b,S.rows(xs)),fits(b,64n),fresh(S.rows(ys),o),ok))
    case False{}:
      present(xs,ys,cur,b,o,K.split(Nat.is_lt(b,S.rows(xs)),gate(False{},base(xs,b),S.rows(ys),o),ok))

def L.visit(xs,ys,cur,node,ok):
  +xs = xs
  +node = node
  +b = L.chunk(node)
  correct(L.grows(xs,b),xs,ys,cur,b,L.offset(node),ok)

def Safety.total(xs,ys,cur,node,ok):
  +xs = xs
  +ys = ys
  +cur = cur
  +node = node
  (L.outcome(xs,ys,cur,node),L.visit(xs,ys,cur,node,ok))

def Safety.satisfiable():
  ([],([],(1n,(0n,{==}))))
