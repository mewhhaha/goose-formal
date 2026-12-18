import Base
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

def guard(+neg: Bool, +inside: Bool, +kind: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(neg),
    S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(26n)))

def call(+neg: Bool, +inside: Bool, +kind: Nat, +first: Nat, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(guard(neg,inside,kind),S.bit(False{}),S.bind(S.within(inside,S.word(first)),f))

def entry(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  call(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n),D.value(xs,i,4n),
    +v => L.cursor(1n+S.rows(xs),C.inputs(xs,i),v))

def evaluated(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i),p) == S.choose(
    guard(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n)),S.bit(False{}),
    S.seq(D.seed(xs,i,4n),G.execute(T.loop(1n+S.rows(xs)),G.Bind{2n,D.seed(xs,i,4n),C.inputs(xs,i)},p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i),p) == entry(xs,i) : S.Value}:
  +first = D.seed(xs,i,4n)
  +env = C.inputs(xs,i)
  +skip = guard(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n))
  %T.translate(1n+S.rows(xs),env,first,p) :
    {G.eval(C.tree(),env,p) == S.choose(skip,S.bit(False{}),S.seq(first,_)) : S.Value}
  evaluated(xs,i,p)

def test(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe32{},S.Exact{},v,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.widen32(v),S.word(2n)))),S.word(57n)))

def child(+xs: List<&2,List<&2,Nat>>, +r: Nat) ->
  {test(xs,S.word(r)) == H.probe(xs,D.wide(r),L.test(),L.tag()) : S.Value}:
  +j = D.wide(r)
  %J.zero(r) :
    {test(xs,S.word(r)) == H.read(Cmp.is_lt(_),Nat.is_lt(j,S.rows(xs)),H.inspect(xs,j,L.test(),L.tag())) : S.Value}
  P.direct(Z.compare32(r,0n),Nat.is_lt(j,S.rows(xs)),D.value(xs,j,2n),57n)

def state(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,C.inputs(xs,i),S.word(j))

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,xs,i,j) == L.scan(n,xs,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +a = D.wide(j)
      +r = D.value(xs,a,8n)
      +next = D.value(xs,a,6n)
      +hit = H.probe(xs,D.wide(r),L.test(),L.tag())
      +inside = Nat.is_lt(a,S.rows(xs))
      %link(k,xs,i,next) :
        {state(1n+k,xs,i,j) == H.step(Cmp.is_lt(Z.compare(a,0n)),inside,hit,False{},a,_) : S.Value}
      %J.zero(j) :
        {state(1n+k,xs,i,j) == H.step(Cmp.is_lt(_),inside,hit,False{},a,state(k,xs,i,next)) : S.Value}
      P.step(Z.compare32(j,0n),inside,r,next,False{},a,+v => test(xs,v),
        +v => L.cursor(k,C.inputs(xs,i),v),hit,child(xs,r))

def result(+neg: Bool, +inside: Bool, +kind: Nat, +first: Nat, f: @+v:S.Value -> S.Value) ->
  {call(neg,inside,kind,first,f) == P.start(neg,inside,Nat.is_ne(D.wide(kind),26n),f(S.word(first))) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: P.select(Nat.is_ne(D.wide(kind),26n),f(S.word(first)))

def agreement(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(xs,i) == L.result(xs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +inside = Nat.is_lt(i,S.rows(xs))
  %link(n,xs,i,first) :
    {entry(xs,i) == P.start(neg,inside,L.skip(xs,i),_) : S.Value}
  result(neg,inside,D.value(xs,i,2n),first,+v => L.cursor(n,C.inputs(xs,i),v))

def valid(+xs: List<&2,List<&2,Nat>>, first: Nat) -> Bool:
  S.guarded(1n+S.rows(xs),xs,6n,True{},8n,True{},xs,L.test(),D.wide(first))

def condition(+xs: List<&2,List<&2,Nat>>, +neg: Bool, +inside: Bool, kind: Nat, first: Nat) -> S.Value:
  +tag = S.binary(S.Ne{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(26n))
  +path = S.check_guarded(S.widen32(S.within(inside,S.word(first))),S.table(xs),6n,True{},8n,True{},S.table(xs),L.test())
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(inside),S.binary(S.Or{},S.Exact{},tag,path),S.bit(False{})))

def check(+xs: List<&2,List<&2,Nat>>, +neg: Bool, +inside: Bool, +kind: Nat, +first: Nat) ->
  {condition(xs,neg,inside,kind,first) ==
   S.bit(Bool.or(neg,Bool.and(inside,Bool.or(Nat.is_ne(D.wide(kind),26n),valid(xs,first))))) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: P.either(Nat.is_ne(D.wide(kind),26n),valid(xs,first))

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {G.eval(R.entry(),C.inputs(xs,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  H.Total(False{},L.result(xs,i)):
  +n : Nat = 1n+S.rows(xs)
  +first = D.value(xs,i,4n)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +inside = Nat.is_lt(i,S.rows(xs))
  +b = Bool.or(neg,Bool.and(inside,Bool.or(L.skip(xs,i),valid(xs,first))))
  P.done(neg,inside,L.skip(xs,i),L.scan(n,xs,first),valid(xs,first),
    D.truth(b,(%check(xs,neg,inside,D.value(xs,i,2n),first) : {_ == S.bit(True{}) : S.Value} ok)),
    path => H.finite(n,xs,xs,D.wide(first),6n,True{},8n,True{},L.test(),L.tag(),False{},path))
