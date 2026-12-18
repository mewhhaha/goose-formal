import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./GuardedPath.bend as H
import ./WalkAgreement.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as R
import ./LAWS.bend as L
import ./GuardedSource.bend as P

def guard(+inside: Bool, +kind: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(kind)),S.word(16n)),S.word(0n))

def call(+inside: Bool, +kind: Nat, +first: Nat, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(guard(inside,kind),S.bit(False{}),S.bind(S.within(inside,S.word(first)),f))

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  call(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,1n),D.value(xs,i,4n),
    +v => L.cursor(1n+S.rows(xs),C.inputs(xs,ys,i),v))

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == S.choose(
    guard(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,1n)),S.bit(False{}),
    S.seq(D.seed(xs,i,4n),G.execute(T.loop(1n+S.rows(xs)),G.Bind{2n,D.seed(xs,i,4n),C.inputs(xs,ys,i)},p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == entry(xs,ys,i) : S.Value}:
  +first = D.seed(xs,i,4n)
  +env = C.inputs(xs,ys,i)
  +skip = guard(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,1n))
  %T.translate(1n+S.rows(xs),env,first,p) :
    {G.eval(C.tree(),env,p) == S.choose(skip,S.bit(False{}),S.seq(first,_)) : S.Value}
  evaluated(xs,ys,i,p)

def element(ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.table(ys),S.apply(~S.pair,v,S.word(0n))),S.word(6n)))

def test(+ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe32{},S.Exact{},v,S.word(0n)),
      S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(v),S.word(0n))),S.word(7n))),
    S.bind(S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(v),S.word(1n))),+e => element(ys,e)),
    S.bit(False{}))

def select(+gate: Bool, +sign: Cmp, +inside: Bool, +kind: Nat) ->
  {S.choose(S.bit(gate),S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
     S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(6n))),S.bit(False{})) ==
   Bool.pick(S.Value,gate,H.read(Cmp.is_lt(sign),inside,S.bit(Nat.is_eq(kind,6n))),S.bit(False{})) : S.Value}:
  match gate sign inside:
    case False{} _ _: {==}
    case True{} LT{} _: {==}
    case True{} EQ{} True{}: {==}
    case True{} EQ{} False{}: {==}
    case True{} GT{} True{}: {==}
    case True{} GT{} False{}: {==}

def reference(+sign: Cmp, +inside: Bool, +kind: Nat, +e: Nat, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(7n))),
      S.bind(S.within(inside,S.word(e)),+v => element(ys,v)),S.bit(False{})) ==
   H.read(Cmp.is_lt(sign),inside,Bool.pick(S.Value,Nat.is_eq(kind,7n),
      H.read(Cmp.is_lt(Z.compare(e,0n)),Nat.is_lt(e,S.rows(ys)),S.bit(Nat.is_eq(D.value(ys,e,0n),6n))),S.bit(False{}))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: select(Nat.is_eq(kind,7n),Z.compare(e,0n),Nat.is_lt(e,S.rows(ys)),D.value(ys,e,0n))
    case GT{} True{}: select(Nat.is_eq(kind,7n),Z.compare(e,0n),Nat.is_lt(e,S.rows(ys)),D.value(ys,e,0n))

def child(+ys: List<&2,List<&2,Nat>>, +r: Nat) ->
  {test(ys,S.word(r)) == H.probe(ys,D.wide(r),L.test(),L.tag()) : S.Value}:
  +j = D.wide(r)
  %J.zero(r) :
    {test(ys,S.word(r)) == H.read(Cmp.is_lt(_),Nat.is_lt(j,S.rows(ys)),H.inspect(ys,j,L.test(),L.tag())) : S.Value}
  reference(Z.compare32(r,0n),Nat.is_lt(j,S.rows(ys)),D.value(ys,j,0n),D.value(ys,j,1n),ys)

def state(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,C.inputs(xs,ys,i),S.word(j))

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,xs,ys,i,j) == L.scan(n,xs,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +a = D.wide(j)
      +r = D.value(xs,a,10n)
      +next = D.value(xs,a,6n)
      +hit = H.probe(ys,D.wide(r),L.test(),L.tag())
      +inside = Nat.is_lt(a,S.rows(xs))
      %link(k,xs,ys,i,next) :
        {state(1n+k,xs,ys,i,j) == H.step(Cmp.is_lt(Z.compare(a,0n)),inside,hit,False{},a,_) : S.Value}
      %J.zero(j) :
        {state(1n+k,xs,ys,i,j) == H.step(Cmp.is_lt(_),inside,hit,False{},a,state(k,xs,ys,i,next)) : S.Value}
      P.step(Z.compare32(j,0n),inside,r,next,False{},a,+v => test(ys,v),
        +v => L.cursor(k,C.inputs(xs,ys,i),v),hit,child(ys,r))

def result(+inside: Bool, +kind: Nat, +first: Nat, f: @+v:S.Value -> S.Value) ->
  {call(inside,kind,first,f) == P.start(False{},inside,Nat.is_ne(B.masked(64n,kind,16n),0n),f(S.word(first))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: P.select(Nat.is_ne(B.masked(64n,kind,16n),0n),f(S.word(first)))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  +inside = Nat.is_lt(i,S.rows(xs))
  %link(n,xs,ys,i,first) :
    {entry(xs,ys,i) == P.start(False{},inside,L.skip(xs,i),_) : S.Value}
  result(inside,D.value(xs,i,1n),first,+v => L.cursor(n,C.inputs(xs,ys,i),v))

def valid(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, first: Nat) -> Bool:
  S.guarded(1n+S.rows(xs),xs,6n,True{},10n,True{},ys,L.test(),D.wide(first))

def condition(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +inside: Bool, kind: Nat, first: Nat) -> S.Value:
  +tag = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(kind)),S.word(16n)),S.word(0n))
  +path = S.check_guarded(S.widen32(S.within(inside,S.word(first))),S.table(xs),6n,True{},10n,True{},S.table(ys),L.test())
  S.choose(S.bit(inside),S.binary(S.Or{},S.Exact{},tag,path),S.bit(False{}))

def check(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +inside: Bool, +kind: Nat, +first: Nat) ->
  {condition(xs,ys,inside,kind,first) ==
   S.bit(Bool.and(inside,Bool.or(Nat.is_ne(B.masked(64n,kind,16n),0n),valid(xs,ys,first)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: P.either(Nat.is_ne(B.masked(64n,kind,16n),0n),valid(xs,ys,first))

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  H.Total(False{},L.result(xs,ys,i)):
  +n : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  +inside = Nat.is_lt(i,S.rows(xs))
  +b = Bool.and(inside,Bool.or(L.skip(xs,i),valid(xs,ys,first)))
  P.done(False{},inside,L.skip(xs,i),L.scan(n,xs,ys,first),valid(xs,ys,first),
    D.truth(b,(%check(xs,ys,inside,D.value(xs,i,1n),first) : {_ == S.bit(True{}) : S.Value} ok)),
    path => H.finite(n,xs,ys,D.wide(first),6n,True{},10n,True{},L.test(),L.tag(),False{},path))
