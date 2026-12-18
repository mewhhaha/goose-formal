import Base
import ./BINDINGS.bend as N
import ./Semantics.bend as S
import ./Goose.bend as G
import ./FieldAgreement.bend as F

# The bindings still in scope at the field loop include the original
# cache lookup, row index, initial class and sentinel, then their updates.
def context(+r: S.Value,+key: S.Value,+env: G.Env,cursor: S.Value,acc: S.Value) -> G.Env:
  +row = S.bind(key,+at => S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,5n),at),at)))
  G.Bind{N.size_cursor(),cursor,G.Bind{N.size_class(),acc,G.Bind{N.size_cursor(),S.boundary(True{},0n),
    G.Bind{N.size_class(),S.word(0n),G.Bind{N.size_at(),row,G.Bind{N.size_hit(),N.cached(r,key,S.word(0n)),
      G.Bind{N.size_id(),key,G.Bind{N.size_owner(),r,env}}}}}}}}

def fill(path: F.Paths()) -> F.Query():
  +r => +key => +env => N.start(r,key,+owner => +i => +a => path(context(r,key,env,i,a)))

def in_model(+p: S.Schedule) ->
  {F.model(S.Query{p}) == fill(F.lower(p)) : F.Query()}:
  {==}

def in_capture(+code: G.Expr) ->
  {F.source(G.Block{N.region(code)}) == fill(F.upper(code)) : F.Query()}:
  {==}

def rejoin(+n: Nat,+child: G.Expr) ->
  {G.Block{G.plug(N.region(N.fold()),n,child)} ==
    G.Block{N.region(F.loop(n,n,child))} : G.Expr}:
  {==}

def ranked() ->
  {N.size() == G.Block{G.Ranked{N.size_owner(),5n,4n,N.region(N.fold())}} : G.Expr}:
  {==}

def tree(depth: Nat,links: Nat) -> G.Expr:
  G.descend(depth,links,N.region(N.fold()))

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
      %Equal.sym(G.Expr,tree(1n+n,links),G.Block{N.region(c)},rejoin(links,child)) :
        {F.model(S.Query{p}) == F.source(_) : F.Query()}
      %Equal.sym(F.Query(),F.source(G.Block{N.region(c)}),fill(F.upper(c)),in_capture(c)) :
        {F.model(S.Query{p}) == _ : F.Query()}
      %F.walk(links,links,plan,child,theorem(n,links)) :
        {F.model(S.Query{p}) == fill(_) : F.Query()}
      in_model(p)
