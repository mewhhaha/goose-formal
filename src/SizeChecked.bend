import Base
import ./LayoutSchedule.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as T
import ./Capture.bend as C
import ./FieldAgreement.bend as F
import ./SizeCheckRead.bend as A
import ./SizeClass.bend as D
import ./SizeSource.bend as U
import ./SizeVisit.bend as L
import ./SizePlan.bend as P

def body() -> G.Expr:
  K.enforce(C.region0(C.fold0()),T.rules())

def tree(depth: Nat,links: Nat) -> G.Expr:
  G.descend(depth,links,body())

# The checked child is inserted after every argument has been bound.
# The step still has its original guard, arguments, maximum and next link.
def rejoin(+n: Nat,+child: G.Expr) ->
  {G.Block{G.plug(body(),n,child)} ==
    G.Block{G.plug(A.region(),0n,F.loop(n,n,child))} : G.Expr}:
  {==}

def schedule(n: Nat,+links: Nat) -> {A.code(S.schedule(n,links)) == tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +fields = S.passes(links,S.schedule(n,links))
      +child = tree(n,links)
      +r = A.region()
      %Equal.sym(G.Expr,tree(1n+n,links),G.Block{G.plug(r,0n,F.loop(links,links,child))},rejoin(links,child)) :
        {G.Block{G.plug(r,0n,A.code(fields))} == _ : G.Expr}
      %P.loop(r,links,links,S.schedule(n,links),child,schedule(n,links)) :
        {G.Block{G.plug(r,0n,A.code(fields))} == G.Block{G.plug(r,0n,_)} : G.Expr}
      {==}

def Goal(query: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: P.Call(A.region(),s,S.Exact{},xs)
    case False{}: P.Walk(A.code(s),s,S.Exact{},xs)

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
      L.simulate(A.region(),sub,rest,S.Exact{},xs,induction(sub,True{},xs,J.head(a,b,J.both(a,b,valid))),
        induction(rest,False{},xs,J.tail(a,b,J.both(a,b,valid))))
    case S.NoChild{} False{}:
      J.absurd(Goal(False{},S.NoChild{},xs),J.impossible(valid))
    case S.Exhausted{} True{}:
      J.absurd(Goal(True{},S.Exhausted{},xs),J.impossible(valid))
    case S.Query{fields} False{}:
      J.absurd(Goal(False{},S.Query{fields},xs),J.impossible(valid))
    case S.Visit{sub,rest} True{}:
      J.absurd(Goal(True{},S.Visit{sub,rest},xs),J.impossible(valid))

def result(depth: Nat,links: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  D.value(xs,D.run(S.schedule(depth,links),S.Exact{},xs,ys,D.At{S.bits64(i)},D.Class0{}))

def run(+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.execute(tree(depth,links),C.inputs(xs,ys,i),S.Exact{}) == result(depth,links,xs,ys,i) : S.Value}:
  +s = S.schedule(depth,links)
  %schedule(depth,links) :
    {G.execute(_,C.inputs(xs,ys,i),S.Exact{}) == result(depth,links,xs,ys,i) : S.Value}
  induction(s,True{},xs,J.schedule(depth,links))(ys,S.bits64(i),G.EmptyEnv{})

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i)) ==
    G.Block{tree(1n+S.rows(ys),1n+S.rows(xs))} : G.Expr}:
  {==}

# Peel the outer block without normalizing the instrumented statement
# tree on symbolic data.
def enter(+src: G.Expr,+env: G.Env,+next: G.Expr,+out: S.Value,
          eq: {G.prepare(src,env) == G.Block{next} : G.Expr},
          ok: {G.execute(next,env,S.Exact{}) == out : S.Value}) ->
  {G.eval(src,env,S.Exact{}) == out : S.Value}:
  %Equal.sym(G.Expr,G.prepare(src,env),G.Block{next},eq) :
    {G.execute(_,env,S.Exact{}) == out : S.Value}
  ok

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i),S.Exact{}) ==
    D.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +input = C.inputs(xs,ys,i)
  enter(K.enforce(C.tree(),T.rules()),input,tree(depth,links),D.result(S.Exact{},xs,ys,S.bits64(i)),
    prepared(xs,ys,i),run(depth,links,xs,ys,i))

def calls(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i),S.Exact{}) ==
   G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +input = C.inputs(xs,ys,i)
  +actual = G.eval(C.tree(),input,S.Exact{})
  +with_checks = G.eval(K.enforce(C.tree(),T.rules()),input,S.Exact{})
  +out = D.result(S.Exact{},xs,ys,S.bits64(i))
  Equal.trans(S.Value,with_checks,out,actual,exact(xs,ys,i),
    Equal.sym(S.Value,actual,out,U.source(S.Exact{},xs,ys,i)))
