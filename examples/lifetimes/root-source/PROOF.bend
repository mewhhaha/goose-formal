import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootTables.bend as T
import ./SourceMap.bend as R
import ./LAWS.bend as L

def shown(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def holds(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  %ok : {b == shown(_) : Bool}
    {==}

def refuse(+b: Bool, ok: {S.choose(S.bit(b),S.Fault{},S.bit(False{})) == S.bit(True{}) : S.Value}) -> Empty:
  match b:
    case True{}: E.conflict(%ok : {False{} == shown(_) : Bool} {==})
    case False{}: E.conflict(holds(False{},ok))

def split(+b: Bool, +v: S.Value, ok: {S.choose(S.bit(b),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}:
  match b:
    case True{}: ({==},ok)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {v == S.bit(True{}) : S.Value},E.conflict(holds(False{},ok)))

def positive(+high: Bool, +n: Nat, ok: {Cmp.is_ge(Z.order(high,False{},n,0n)) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def next(+i: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))

def limited(+next: S.Value) -> S.Value:
  S.binary(S.Le{},S.Exact{},next,S.boundary(False{},32n))

def body(+xs: List<&2,List<&2,Nat>>, +next: S.Value, +i: Nat, +v: S.Value) -> S.Value:
  +old = R.record(xs)
  +owner = S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(S.rows(xs)),S.word(i)),
    S.update(S.apply(~S.resize,S.table(xs),S.apply(~S.pair,next,S.Good{S.PendingRow{T.minus()}})),old,R.key()),old)
  +last = S.update(S.apply(~S.revise,S.member(owner,R.key()),
    S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),v))),owner,R.key())
  S.seq(owner,last)

def fit(+r: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,r)),r)

def shape(+xs: List<&2,List<&2,Nat>>, +wl: Nat, +src: Nat) ->
  {M.run(xs,wl,src) == body(xs,next(B.low(64n,wl)),B.low(64n,wl),S.cast32(S.Exact{},S.word64(src))) : S.Value}:
  {==}

def signed(+i: Nat, +rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),rest,S.bit(False{}))

def test(+xs: List<&2,List<&2,Nat>>, +wl: Nat, +src: Nat) ->
  {G.eval(Req.entry(),C.inputs(xs,wl,src),S.Exact{}) ==
   S.choose(S.bit(fit(B.low(64n,src))),signed(S.rows(xs),signed(B.low(64n,wl),limited(next(B.low(64n,wl))))),S.bit(False{})) : S.Value}:
  {==}

def either(+a: Bool, +v: S.Value) -> {S.within(Bool.or(a,True{}),v) == v : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def casting(+a: Bool, +b: Bool, +v: S.Value, ok: {b == True{} : Bool}) -> {S.within(Bool.or(a,b),v) == v : S.Value}:
  %Equal.sym(Bool,b,True{},ok) : {S.within(Bool.or(a,_),v) == v : S.Value}
    either(a,v)

def cast(+r: Nat, ok: {fit(r) == True{} : Bool}) -> {S.cast32(S.Exact{},S.word(r)) == S.word(B.low(32n,r)) : S.Value}:
  casting(Bool.not(Z.high(31n,r)),fit(r),S.word(B.low(32n,r)),ok)

def opened(+b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def small(+safe: Bool, +t: Nat, ok: {limited(S.checked(safe,t)) == S.bit(True{}) : S.Value}) ->
  {safe == True{} : Bool} & {Z.high(32n,t) == False{} : Bool}:
  match safe:
    case True{}: ({==},opened(Z.high(32n,t),holds(Bool.not(Z.high(32n,t)),ok)))
    case False{}: Empty.absurd({False{} == True{} : Bool} & {Z.high(32n,t) == False{} : Bool},refuse(True{},ok))

def safe(+i: Nat) -> Bool:
  S.safe(S.Plus{},63n,i,1n)

def Facts(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat) -> Type:
  {fit(r) == True{} : Bool} & {Z.high(63n,S.rows(xs)) == False{} : Bool} & {Z.high(63n,i) == False{} : Bool} &
  {safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}

def third(+i: Nat, both: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool} & {limited(next(i)) == S.bit(True{}) : S.Value}) ->
  {Z.high(63n,i) == False{} : Bool} & {safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}:
  (sign,rest) = both
  (positive(Z.high(63n,i),i,sign),small(safe(i),S.sum(64n,i,1n),rest))

def second(+xs: List<&2,List<&2,Nat>>, +i: Nat,
           both: {Cmp.is_ge(Z.compare(S.rows(xs),0n)) == True{} : Bool} & {signed(i,limited(next(i))) == S.bit(True{}) : S.Value}) ->
  {Z.high(63n,S.rows(xs)) == False{} : Bool} & {Z.high(63n,i) == False{} : Bool} &
  {safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}:
  (long,rest) = both
  (positive(Z.high(63n,S.rows(xs)),S.rows(xs),long),third(i,split(Cmp.is_ge(Z.compare(i,0n)),limited(next(i)),rest)))

def first(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat,
          both: {fit(r) == True{} : Bool} & {signed(S.rows(xs),signed(i,limited(next(i)))) == S.bit(True{}) : S.Value}) -> Facts(xs,i,r):
  (fits,rest) = both
  (fits,second(xs,i,split(Cmp.is_ge(Z.compare(S.rows(xs),0n)),signed(i,limited(next(i))),rest)))

def facts(+xs: List<&2,List<&2,Nat>>, +wl: Nat, +src: Nat, allowed: L.Allowed(xs,wl,src)) -> Facts(xs,B.low(64n,wl),B.low(64n,src)):
  +i = B.low(64n,wl)
  +r = B.low(64n,src)
  first(xs,i,r,split(fit(r),signed(S.rows(xs),signed(i,limited(next(i)))),
    %test(xs,wl,src) : {_ == S.bit(True{}) : S.Value} allowed))

def unchecked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {body(xs,S.word(S.sum(64n,i,1n)),i,S.word(v)) == R.source(xs,i,v) : S.Value}:
  {==}

# Compose with every word opaque, so no literal bound is expanded.
def stored(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +narrow: S.Value, +run: S.Value,
           start: {run == body(xs,next(i),i,narrow) : S.Value}, fits: {narrow == S.word(B.low(32n,r)) : S.Value},
           long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool},
           sure: {safe(i) == True{} : Bool}, low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {run == R.record(T.written(T.minus(),xs,i,B.low(32n,r))) : S.Value}:
  +v = B.low(32n,r)
  +t = S.sum(64n,i,1n)
  +goal = R.record(T.written(T.minus(),xs,i,v))
  %Equal.sym(S.Value,run,body(xs,next(i),i,narrow),start) : {_ == goal : S.Value}
  %Equal.sym(S.Value,narrow,S.word(v),fits) : {body(xs,next(i),i,_) == goal : S.Value}
  %Equal.sym(Bool,safe(i),True{},sure) : {body(xs,S.checked(_,t),i,S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,body(xs,S.word(t),i,S.word(v)),R.source(xs,i,v),unchecked(xs,i,v)) : {_ == goal : S.Value}
    R.result(xs,i,v,long,sign,low)

def same(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},E.conflict(ok))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},E.conflict(ok))
    case 1n+i 1n+j:
      %same(i,j,ok) : {1n+i == 1n+_ : Nat}
        {==}

def loaded(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, fits: {fit(r) == True{} : Bool},
           long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool},
           low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {T.lookup(T.written(T.minus(),xs,i,B.low(32n,r)),i) == S.Word{r} : S.Atom}:
  +v = B.low(32n,r)
  %same(B.extend(31n,32n,v),r,fits) : {T.lookup(T.written(T.minus(),xs,i,v),i) == S.Word{_} : S.Atom}
    T.found(T.minus(),xs,i,v,long,sign,low)

def Answer(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value) -> Type:
  {run == R.record(T.written(T.minus(),xs,i,B.low(32n,r))) : S.Value} &
  {T.lookup(T.written(T.minus(),xs,i,B.low(32n,r)),i) == S.Word{r} : S.Atom}

def Started(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value) -> Data:
  {run == body(xs,next(i),i,S.cast32(S.Exact{},S.word(r))) : S.Value}

def answer(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value, start: Started(xs,i,r,run),
           +fits: {fit(r) == True{} : Bool}, +long: {Z.high(63n,S.rows(xs)) == False{} : Bool},
           +sign: {Z.high(63n,i) == False{} : Bool}, sure: {safe(i) == True{} : Bool},
           +low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) -> Answer(xs,i,r,run):
  (stored(xs,i,r,S.cast32(S.Exact{},S.word(r)),run,start,cast(r,fits),long,sign,sure,low),loaded(xs,i,r,fits,long,sign,low))

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value, start: Started(xs,i,r,run), known: Facts(xs,i,r)) ->
  Answer(xs,i,r,run):
  (fits,a) = known
  (long,b) = a
  (sign,c) = b
  (sure,low) = c
  answer(xs,i,r,run,start,fits,long,sign,sure,low)

def L.source(xs,wl,src,allowed):
  +xs = xs
  +wl = wl
  +src = src
  result(xs,B.low(64n,wl),B.low(64n,src),M.run(xs,wl,src),shape(xs,wl,src),facts(xs,wl,src,allowed))

def successful(+run: S.Value, +ys: List<&2,List<&2,Nat>>, +back: S.Atom, +want: S.Atom,
               both: {run == R.record(ys) : S.Value} & {back == want : S.Atom}) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  (done,_) = both
  (S.Field{3n,S.Table{ys},S.EmptyRecord{}},done)

def Safety.total(xs,wl,src,allowed):
  +xs = xs
  +wl = wl
  +src = src
  +i = B.low(64n,wl)
  +ys = T.written(T.minus(),xs,i,B.low(32n,B.low(64n,src)))
  successful(M.run(xs,wl,src),ys,T.lookup(ys,i),S.Word{B.low(64n,src)},L.source(xs,wl,src,allowed))

# Worker root 0 enlarges an empty map and stores source root 0.
def Safety.satisfiable():
  ([],0n,0n,{==})
