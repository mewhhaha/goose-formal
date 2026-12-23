import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./ByteScan.bend as X
import ./CursorMatch.bend as K
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./TokenCompare.bend as C
import ./TokenMachine.bend as P
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# The emitted comparison of a literal with the bytes at a cursor. Each
# exit of the loop runs the rest of the function, so its two results are
# whole answers of the function and not single bits.

def pick(b: Bool, yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(b),yes,no)

def turn(+order: Cmp, first: Bool, second: Bool, x: Nat, y: Nat, yes: S.Value, +no: S.Value, next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),yes,
    S.choose(S.bit(first),
      S.choose(S.bit(second),S.choose(S.bit(Nat.is_eq(x,y)),
        S.choose(S.bit(Cmp.is_lt(order)),next,S.Fault{}),no),S.Fault{}),S.Fault{}))

def one(+i: Nat, +a: V.Range, +b: V.Range, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  turn(Nat.cmp(i,V.size(a)),M.physical(a,i),M.physical(b,i),M.load(a,i),M.load(b,i),yes,no,next)

def stop(+i: Nat, +a: V.Range, +b: V.Range, +yes: S.Value, +no: S.Value, end: V.Live(0n,i,a)) ->
  {one(i,a,b,yes,no,S.Fault{}) == yes : S.Value}:
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),EQ{},M.done(i,a,end)) :
    {turn(_,M.physical(a,i),M.physical(b,i),M.load(a,i),M.load(b,i),yes,no,S.Fault{}) == yes : S.Value}
  {==}

def step(+same: Bool, +rest: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(same),pick(rest,yes,no),no) == pick(Bool.and(same,rest),yes,no) : S.Value}:
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

def advance(+n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +yes: S.Value, +no: S.Value, +next: S.Value,
            lhs: V.Read(n,i,a), rhs: V.Read(n,i,b),
            body: V.Live(n,1n+i,a) -> V.Live(n,1n+i,b) ->
              {next == pick(V.rest(n,1n+i,a,b),yes,no) : S.Value}) ->
  {one(i,a,b,yes,no,next) == pick(V.rest(1n+n,i,a,b),yes,no) : S.Value}:
  (l,inl,wordl,u) = lhs
  (r,inr,wordr,v) = rhs
  +out = pick(V.rest(1n+n,i,a,b),yes,no)
  +x = M.load(a,i)
  +y = M.load(b,i)
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),LT{},l) :
    {turn(_,M.physical(a,i),M.physical(b,i),x,y,yes,no,next) == out : S.Value}
  %Equal.sym(Bool,M.physical(a,i),True{},inl) :
    {turn(LT{},_,M.physical(b,i),x,y,yes,no,next) == out : S.Value}
  %Equal.sym(Bool,M.physical(b,i),True{},inr) :
    {turn(LT{},True{},_,x,y,yes,no,next) == out : S.Value}
  %Equal.sym(Nat,x,V.byte(a,i),M.byte(V.data(a),V.address(a,i))) :
    {turn(LT{},True{},True{},_,y,yes,no,next) == out : S.Value}
  %Equal.sym(Nat,y,V.byte(b,i),M.byte(V.data(b),V.address(b,i))) :
    {turn(LT{},True{},True{},V.byte(a,i),_,yes,no,next) == out : S.Value}
  %Equal.sym(S.Value,next,pick(V.rest(n,1n+i,a,b),yes,no),body(u)(v)) :
    {turn(LT{},True{},True{},V.byte(a,i),V.byte(b,i),yes,no,_) == out : S.Value}
  step(Nat.is_eq(V.byte(a,i),V.byte(b,i)),V.rest(n,1n+i,a,b),yes,no)

def start(+a: V.Range, +b: V.Range, +yes: S.Value, +no: S.Value, +hit: S.Value, x: V.Valid(a), y: V.Valid(b),
          eq: {V.size(a) == V.size(b) : Nat},
          body: V.Live(V.size(a),0n,a) -> V.Live(V.size(a),0n,b) ->
            {hit == pick(V.rest(V.size(a),0n,a,b),yes,no) : S.Value}) ->
  {hit == pick(V.same(a,b),yes,no) : S.Value}:
  use : V.Live(V.size(b),0n,b) -> {hit == pick(V.same(a,b),yes,no) : S.Value} =
    %eq : (V.Live(_,0n,b) -> {hit == pick(Q.equal(V.content(a),V.bytes(_,0n,b)),yes,no) : S.Value})
    p => body(({==},x))(p)
  use(({==},y))

def dispatch(+size: Bool, +same: Bool, +hit: S.Value, +yes: S.Value, +no: S.Value,
             long: A.Truth(same) -> A.Truth(size),
             loop: A.Truth(size) -> {hit == pick(same,yes,no) : S.Value}) ->
  {pick(size,hit,no) == pick(same,yes,no) : S.Value}:
  match size same:
    case True{} _:
      loop(Unit{})
    case False{} False{}:
      {==}
    case False{} True{}:
      B.never({no == yes : S.Value},long(Unit{}))

def part(+xs: List<&2,Nat>, +v: Nat, +s: Nat) -> V.Range:
  V.Part{v,S.difference(64n,s,v),xs}

def reject(+xs: List<&2,Nat>, +v: Nat, +s: Nat) -> Bool:
  Bool.or(W.greater(v,s),W.greater(s,S.count(xs)))

def flip(+b: Bool, +yes: S.Value, +no: S.Value) ->
  {pick(b,yes,no) == S.choose(S.invert(S.bit(b)),no,yes) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def continue(+bad: Bool, +ok: Bool, +a: V.Range, +ys: List<&2,Nat>, +hit: S.Value, +yes: S.Value, +no: S.Value,
             pass: A.Truth(ok) -> V.Valid(a),
             body: V.Valid(a) -> {hit == pick(V.same(a,V.whole(ys)),yes,no) : S.Value}) ->
  {C.guarded(bad,ok,hit) == S.choose(S.invert(X.plain(C.guarded(bad,ok,V.view(a)),S.view(ys))),no,yes) : S.Value}:
  match bad ok:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      +goal = S.choose(S.invert(X.plain(V.view(a),S.view(ys))),no,yes)
      V.again(V.fits(a),{hit == goal : S.Value},pass(Unit{}),u => v =>
        %Equal.sym(S.Value,hit,pick(V.same(a,V.whole(ys)),yes,no),body(u)) : {_ == goal : S.Value}
        %Equal.sym(S.Value,X.plain(V.view(a),S.view(ys)),S.bit(V.same(a,V.whole(ys))),
            V.compare(a,V.whole(ys),v,V.valid(ys))) :
          {pick(V.same(a,V.whole(ys)),yes,no) == S.choose(S.invert(_),no,yes) : S.Value}
        flip(V.same(a,V.whole(ys)),yes,no))

# Both branches of the first test, for the wrapped end s.
def machine(+xs: List<&2,Nat>, +v: Nat, +s: Nat, hit: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(Z.compare(s,S.count(xs)))),
    C.guarded(reject(xs,v,s),V.fits(part(xs,v,s)),hit),K.miss(v))

def branch(+order: Cmp, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Cmp.is_le(order)),yes,no) == S.choose(S.bit(Cmp.is_gt(order)),no,yes) : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def moved(s: Nat) -> S.Value:
  S.Good{S.Pair{S.Bit{True{}},S.Word{s}}}

def result(+m: Nat, +xs: List<&2,Nat>, +v: Nat, +s: Nat, +ys: List<&2,Nat>, +hit: S.Value,
           body: V.Valid(part(xs,v,s)) ->
             {hit == pick(V.same(part(xs,v,s),V.whole(ys)),moved(s),K.miss(v)) : S.Value}) ->
  {machine(xs,v,s,hit) == K.source(S.Modulo{m},xs,v,S.word(s),ys) : S.Value}:
  +a = part(xs,v,s)
  +order = Z.compare(s,S.count(xs))
  +value = C.guarded(reject(xs,v,s),V.fits(a),hit)
  +out = K.source(S.Modulo{m},xs,v,S.word(s),ys)
  %Equal.sym(S.Value,S.choose(S.bit(Cmp.is_le(order)),value,K.miss(v)),S.choose(S.bit(Cmp.is_gt(order)),K.miss(v),value),
      branch(order,value,K.miss(v))) : {_ == out : S.Value}
  %P.slice(xs,v,s) :
    {S.choose(S.bit(Cmp.is_gt(order)),K.miss(v),value) ==
     S.choose(S.bit(Cmp.is_gt(order)),K.miss(v),S.choose(S.invert(X.plain(_,S.view(ys))),K.miss(v),moved(s))) : S.Value}
  %continue(reject(xs,v,s),V.fits(a),a,ys,hit,moved(s),K.miss(v),p => p,body) :
    {S.choose(S.bit(Cmp.is_gt(order)),K.miss(v),value) == S.choose(S.bit(Cmp.is_gt(order)),K.miss(v),_) : S.Value}
  {==}
