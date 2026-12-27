import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./CodeJoin.bend as J
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticCell.bend as M

# The four integer ranges have different counters and bound locals.
# In particular the rotation resets local 9, previously the row index.
type Stage is Data:
  Seed{}
  Outer{}
  Inner{}
  Rotate{}

def loop(s: Stage) -> W.Code:
  match s:
    case Seed{}: Q.seed_loop()
    case Outer{}: Q.outer_loop()
    case Inner{}: Q.inner_loop()
    case Rotate{}: Q.copy_loop()

def core(s: Stage) -> W.Code:
  match s:
    case Seed{}: Q.seed()
    case Outer{}: Q.outer()
    case Inner{}: Q.inner()
    case Rotate{}: Q.rotate()

def prefix(s: Stage) -> W.Code:
  match s:
    case Seed{}: Q.select(Q.body(),117n,6n)
    case Outer{}: Q.select(Q.body(),124n,6n)
    case Inner{}: Q.select(Q.outer(),40n,6n)
    case Rotate{}: Q.select(Q.outer(),48n,6n)

def counter(s: Stage) -> Nat:
  match s:
    case Seed{}: 6n
    case Outer{}: 6n
    case Inner{}: 11n
    case Rotate{}: 9n

def bound(s: Stage) -> Nat:
  match s:
    case Seed{}: 7n
    case Outer{}: 4n
    case Inner{}: 12n
    case Rotate{}: 10n

def variable(s: Stage) -> Nat:
  match s:
    case Seed{}: 8n
    case Outer{}: 9n
    case Inner{}: 13n
    case Rotate{}: 11n

def input(s: Stage) -> Nat:
  match s:
    case Seed{}: 5n
    case Outer{}: 4n
    case Inner{}: 5n
    case Rotate{}: 5n

def local(s: Stage) -> Nat:
  match s:
    case Seed{}: 9n
    case Outer{}: 10n
    case Inner{}: 14n
    case Rotate{}: 18n

def start(s: Stage) -> G.Expr:
  match s:
    case Seed{}: T.seed_from()
    case Outer{}: T.outer_from()
    case Inner{}: T.inner_from()
    case Rotate{}: T.copy_from()

def stop(s: Stage) -> G.Expr:
  match s:
    case Seed{}: T.seed_to()
    case Outer{}: T.outer_to()
    case Inner{}: T.inner_to()
    case Rotate{}: T.copy_to()

def test(s: Stage) -> G.Expr:
  match s:
    case Seed{}: T.seed_test()
    case Outer{}: T.outer_test()
    case Inner{}: T.inner_test()
    case Rotate{}: T.copy_test()

def env(s: Stage,n: Nat) -> G.Env:
  match s:
    case Seed{}: G.Bind{4n,S.word(n),G.EmptyEnv{}}
    case Outer{}: G.Bind{3n,S.word(n),G.EmptyEnv{}}
    case Inner{}: G.Bind{4n,S.word(n),G.EmptyEnv{}}
    case Rotate{}: G.Bind{4n,S.word(n),G.EmptyEnv{}}

def head(s: Stage) -> W.Code: Q.select(loop(s),0n,6n)
def tail(s: Stage) -> W.Code: Q.select(loop(s),7n,5n)

def split(+s: Stage) ->
  {J.emit(J.prefix(head(s)),W.Block{core(s),tail(s)}) == loop(s) : W.Code}:
  match s:
    case Seed{}: {==}
    case Outer{}: {==}
    case Inner{}: {==}
    case Rotate{}: {==}

def endpoints(+s: Stage,n: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> S.Value:
  +f = D.run(prefix(s),W.SetAt{input(s),W.Long{n},ls},g,m)
  S.apply(~S.pair,M.word(counter(s),f),M.word(bound(s),f))

def source(+s: Stage,+n: Nat,+m: Nat) -> S.Value:
  S.apply(~S.pair,G.eval(start(s),env(s,n),S.Modulo{m}),G.eval(stop(s),env(s,n),S.Modulo{m}))

def prepare(+s: Stage,+n: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals,g: D.Grid,+m: Nat) ->
  {endpoints(s,n,D.input(p,xs,ls),g,m) == source(s,n,m) : S.Value}:
  match s g:
    case Seed{} D.Rows{a,b,c,x,y,z}: {==}
    case Outer{} D.Rows{a,b,c,x,y,z}: {==}
    case Inner{} D.Rows{a,b,c,x,y,z}: {==}
    case Rotate{} D.Rows{a,b,c,x,y,z}: {==}

def locals(+s: Stage,i: Nat,n: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{counter(s),W.Long{i},W.SetAt{bound(s),W.Long{n},ls}}

def check(+s: Stage,i: Nat,n: Nat,ls: W.Locals,g: D.Grid,m: Nat) -> W.Flow:
  D.run(head(s),locals(s,i,n,ls),g,m)

def gates(bit: Bool,key: Nat,i: Nat,+ls: W.Locals,+st: W.State) -> W.Flow:
  W.Fork{bit,W.Jump{1n,ls,st},W.Run{W.SetAt{key,W.Long{i},ls},W.EmptyStack{},st}}

def header(+s: Stage,+i: Nat,+n: Nat,+ls: W.Locals,+g: D.Grid,m: Nat) ->
  {check(s,i,n,ls,g,m) ==
   gates(Cmp.is_ge(Z.compare(i,n)),variable(s),i,locals(s,i,n,ls),D.state(g)) : W.Flow}:
  match s:
    case Seed{}: {==}
    case Outer{}: {==}
    case Inner{}: {==}
    case Rotate{}: {==}

def active(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: S.bit(True{})
    case W.Jump{1n,ls,st}: S.bit(False{})
    case W.Fork{bit,yes,no}: S.choose(S.bit(bit),active(yes),active(no))
    case _: S.Fault{}

def signed(+c: Cmp,key: Nat,i: Nat,ls: W.Locals,st: W.State) ->
  {active(gates(Cmp.is_ge(c),key,i,ls,st)) == S.bit(Cmp.is_lt(c)) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def guard(+s: Stage,i: Nat,n: Nat,m: Nat) -> S.Value:
  G.eval(test(s),G.Bind{local(s),S.word(i),env(s,n)},S.Modulo{m})

def bound_test(+s: Stage,+i: Nat,+n: Nat,m: Nat) ->
  {guard(s,i,n,m) == S.bit(Cmp.is_lt(Z.compare(i,S.sum(64n,n,1n)))) : S.Value}:
  match s:
    case Seed{}: {==}
    case Outer{}: {==}
    case Inner{}: {==}
    case Rotate{}: {==}

def enter(+s: Stage,+i: Nat,+n: Nat,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {active(check(s,i,S.sum(64n,n,1n),ls,g,m)) == guard(s,i,n,m) : S.Value}:
  +end = S.sum(64n,n,1n)
  +c = Z.compare(i,end)
  +args = locals(s,i,end,ls)
  +next = gates(Cmp.is_ge(c),variable(s),i,args,D.state(g))
  %Equal.sym(W.Flow,check(s,i,end,ls,g,m),next,header(s,i,end,ls,g,m)) :
    {active(_) == guard(s,i,n,m) : S.Value}
  %Equal.sym(S.Value,guard(s,i,n,m),S.bit(Cmp.is_lt(c)),bound_test(s,i,n,m)) :
    {active(next) == _ : S.Value}
  signed(c,variable(s),i,args,D.state(g))

def back(+s: Stage,+i: Nat,+ls: W.Locals,g: D.Grid,m: Nat) -> W.Flow:
  D.run(tail(s),W.SetAt{counter(s),W.Long{i},ls},g,m)

def step(+s: Stage,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{counter(s),W.Long{S.sum(64n,i,1n)},W.SetAt{counter(s),W.Long{i},ls}}

def advance(+s: Stage,+i: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid,m: Nat) ->
  {back(s,i,D.input(p,xs,ls),g,m) == W.Jump{0n,step(s,i,D.input(p,xs,ls)),D.state(g)} : W.Flow}:
  match s:
    case Seed{}: {==}
    case Outer{}: {==}
    case Inner{}: {==}
    case Rotate{}: {==}
