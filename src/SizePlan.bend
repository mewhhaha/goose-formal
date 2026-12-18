import Base
import ./BINDINGS.bend as N
import ./FieldAgreement.bend as F
import ./QueryAgreement.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./SizeClass.bend as D

def visit(head: G.Expr,rest: G.Expr) -> G.Expr:
  G.If{N.gate(),G.Let{N.size_row(),F.step(head,0n),
    G.Let{N.size_cursor(),G.Second{G.Name{N.size_row()}},
    G.Let{N.size_class(),G.First{G.First{G.Name{N.size_row()}}},
    G.Let{N.size_owner(),G.Second{G.First{G.Name{N.size_row()}}},rest}}}},
    G.Pair{G.Name{N.size_class()},G.Name{N.size_owner()}}}

# Fill only the field loop in each recursive query. The same proof
# works for the captured region and a region with inserted call checks.
def template() -> G.Expr:
  N.region(G.Recur{})

def emit(+region: G.Expr,s: S.Schedule) -> G.Expr:
  match s:
    case S.Query{fields}: G.Block{G.plug(region,0n,emit(region,fields))}
    case S.Visit{head,rest}: visit(emit(region,head),emit(region,rest))
    case _: G.Abort{}

def code(s: S.Schedule) -> G.Expr:
  emit(template(),s)

def loop(+region: G.Expr,n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,+same: {emit(region,sub) == child : G.Expr}) ->
  {emit(region,S.passes(n,sub)) == F.loop(n,links,child) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      %same : {visit(emit(region,sub),emit(region,S.passes(n,sub))) == visit(_,F.loop(n,links,child)) : G.Expr}
      %loop(region,n,links,sub,child,same) :
        {visit(emit(region,sub),emit(region,S.passes(n,sub))) == visit(emit(region,sub),_) : G.Expr}
      {==}

def source(n: Nat,+links: Nat) -> {code(S.schedule(n,links)) == A.tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +fields = S.passes(links,S.schedule(n,links))
      +child = A.tree(n,links)
      %Equal.sym(G.Expr,A.tree(1n+n,links),G.Block{N.region(F.loop(links,links,child))},A.rejoin(links,child)) :
        {G.Block{N.region(code(fields))} == _ : G.Expr}
      %loop(template(),links,links,S.schedule(n,links),child,source(n,links)) :
        {G.Block{N.region(code(fields))} == G.Block{N.region(_)} : G.Expr}
      {==}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def environment(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat, env: G.Env) -> G.Env:
  G.Bind{N.size_id(),S.word(i),G.Bind{N.size_owner(),input(xs,ys),env}}

def Call(+region: G.Expr,+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env ->
  {G.execute(emit(region,plan),environment(xs,ys,i,env),p) ==
    D.value(xs,D.run(plan,p,xs,ys,D.At{i},D.Class0{})) : S.Value}

def Walk(+body: G.Expr,+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+a: D.Class -> @+env: G.Env ->
  @r: {G.lookup(env,N.size_owner()) == input(xs,ys) : S.Value} ->
  @i: {G.lookup(env,N.size_cursor()) == D.index(at) : S.Value} ->
  @v: {G.lookup(env,N.size_class()) == S.word(D.size(a)) : S.Value} ->
  {G.execute(body,env,p) == D.value(xs,D.run(plan,p,xs,ys,at,a)) : S.Value}

def Query(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  Call(template(),plan,p,xs)

def Fields(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  Walk(code(plan),plan,p,xs)

def Goal(query: Bool,plan: S.Schedule,p: S.Policy,xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Query(plan,p,xs)
    case False{}: Fields(plan,p,xs)
