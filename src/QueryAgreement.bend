import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as Q
import ./FieldAgreement.bend as F

# The bindings still in scope at the field loop include the original
# cache lookup, row index, initial class and sentinel, then their updates.
def context(+r: S.Value,+key: S.Value,+env: G.Env,cursor: S.Value,acc: S.Value) -> G.Env:
  +row = S.bind(key,+at => S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,5n),at),at)))
  G.Bind{8n,cursor,G.Bind{7n,acc,G.Bind{8n,S.boundary(True{},0n),
    G.Bind{7n,S.word(0n),G.Bind{6n,row,G.Bind{5n,M.callee0(r,key,S.word(0n)),
      G.Bind{1n,key,G.Bind{0n,r,env}}}}}}}}

def fill(path: F.Paths()) -> F.Query():
  +r => +key => +env => M.start0(r,key,+owner => +i => +a => path(context(r,key,env,i,a)))

def in_model(+p: S.Schedule) ->
  {F.model(S.Query{p}) == fill(F.lower(p)) : F.Query()}:
  {==}

def in_capture(+code: G.Expr) ->
  {F.source(G.Block{Q.region0(code)}) == fill(F.upper(code)) : F.Query()}:
  {==}

def rejoin(+n: Nat,+child: G.Expr) ->
  {G.Block{G.plug(Q.region0(Q.fold0()),n,child)} ==
    G.Block{Q.region0(F.loop(n,n,child))} : G.Expr}:
  {==}

def tree(depth: Nat,links: Nat) -> G.Expr:
  G.descend(depth,links,Q.region0(Q.fold0()))

# The outer induction provides a child theorem to every field of a
# query. Both zero budgets are strict faults. No assumption of a
# well-formed graph or a sound initial cache is used for agreement.
def theorem(depth: Nat,+links: Nat) ->
  F.Call(S.schedule(depth,links),tree(depth,links)):
  match depth:
    case 0n:
      {==}
    case 1n+n:
      +n = n
      +plan = S.schedule(n,links)
      +child = tree(n,links)
      +p = S.passes(links,plan)
      +c = F.loop(links,links,child)
      %Equal.sym(G.Expr,tree(1n+n,links),G.Block{Q.region0(c)},rejoin(links,child)) :
        {F.model(S.Query{p}) == F.source(_) : F.Query()}
      %Equal.sym(F.Query(),F.source(G.Block{Q.region0(c)}),fill(F.upper(c)),in_capture(c)) :
        {F.model(S.Query{p}) == _ : F.Query()}
      %F.walk(links,links,plan,child,theorem(n,links)) :
        {F.model(S.Query{p}) == fill(_) : F.Query()}
      in_model(p)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == G.eval(Q.tree(),Q.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +r = S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))
  +depth = S.visits(S.member(r,5n))
  +links = S.visits(S.member(r,4n))
  F.use(S.schedule(depth,links),tree(depth,links),theorem(depth,links),r,S.word64(i),G.EmptyEnv{})
