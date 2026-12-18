import Base
import ./LayoutSchedule.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as T
import ./BINDINGS.bend as N
import ./FieldAgreement.bend as F
import ./SizeCheckRead.bend as A
import ./SizeClass.bend as D
import ./SizeVisit.bend as L
import ./SizePlan.bend as P

def body() -> G.Expr:
  K.enforce(N.region(N.fold()),T.rules())

def tree(depth: Nat,links: Nat) -> G.Expr:
  G.descend(depth,links,body())

# The checked child is inserted after every argument has been bound.
# The step still has its original guard, arguments, maximum and next link.
def rejoin(+n: Nat,+child: G.Expr) ->
  {G.Block{G.plug(body(),n,child)} ==
    G.Block{G.plug(A.region(),0n,F.loop(n,n,P.assertion(N.checks(),child)))} : G.Expr}:
  {==}

def schedule(n: Nat,+links: Nat) -> {A.code(S.schedule(n,links)) == tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +fields = S.passes(links,S.schedule(n,links))
      +child = tree(n,links)
      +r = A.region()
      %Equal.sym(G.Expr,tree(1n+n,links),G.Block{G.plug(r,0n,F.loop(links,links,P.assertion(N.checks(),child)))},rejoin(links,child)) :
        {G.Block{G.plug(r,0n,A.code(fields))} == _ : G.Expr}
      %P.loop(N.checks(),r,links,links,S.schedule(n,links),child,schedule(n,links)) :
        {G.Block{G.plug(r,0n,A.code(fields))} == G.Block{G.plug(r,0n,_)} : G.Expr}
      {==}

def Goal(query: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: P.Call(N.checks(),A.region(),s,S.Exact{},xs)
    case False{}: P.Walk(N.checks(),A.code(s),s,S.Exact{},xs)

def induction(+s: S.Schedule,+query: Bool,+xs: List<&2,List<&2,Nat>>,
              +valid: {J.valid(s,query) == True{} : Bool}) -> Goal(query,s,xs):
  match s query:
    case S.NoChild{} True{}:
      +ys => +i => +env => {==}
    case S.Exhausted{} False{}:
      +ys => +at => +a => +env => r => i => v => {==}
    case S.Query{+fields} True{}:
      A.simulate(fields,xs,induction(fields,False{},xs,valid))
    case S.Visit{+sub,+rest} False{}:
      +a = J.valid(sub,True{})
      +b = J.valid(rest,False{})
      L.simulate(N.checks(),A.region(),sub,rest,S.Exact{},xs,induction(sub,True{},xs,J.head(a,b,J.both(a,b,valid))),
        induction(rest,False{},xs,J.tail(a,b,J.both(a,b,valid))))
    case S.NoChild{} False{}:
      J.absurd(Goal(False{},S.NoChild{},xs),J.impossible(valid))
    case S.Exhausted{} True{}:
      J.absurd(Goal(True{},S.Exhausted{},xs),J.impossible(valid))
    case S.Query{fields} False{}:
      J.absurd(Goal(False{},S.Query{fields},xs),J.impossible(valid))
    case S.Visit{sub,rest} True{}:
      J.absurd(Goal(True{},S.Visit{sub,rest},xs),J.impossible(valid))

def run(+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(tree(depth,links),P.environment(xs,ys,i,env),S.Exact{}) ==
    D.value(xs,D.traverse(N.checks(),S.schedule(depth,links),S.Exact{},xs,ys,D.At{i},D.Class0{})) : S.Value}:
  +s = S.schedule(depth,links)
  %schedule(depth,links) :
    {G.execute(_,P.environment(xs,ys,i,env),S.Exact{}) == D.value(xs,D.traverse(N.checks(),s,S.Exact{},xs,ys,D.At{i},D.Class0{})) : S.Value}
  induction(s,True{},xs,J.schedule(depth,links))(ys,i,env)
