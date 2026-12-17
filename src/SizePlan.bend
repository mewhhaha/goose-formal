import Base
import ./Bounds.bend as B
import ./FieldAgreement.bend as F
import ./QueryAgreement.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as Q
import ./SizeClass.bend as D

# Each branch of a schedule has a separate induction hypothesis, even
# when its child schedule is shared with the following field.
def valid(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{fields} True{}: valid(fields,False{})
    case S.Visit{sub,rest} False{}: Bool.and(valid(sub,True{}),valid(rest,False{}))
    case _ _: False{}

def passes(n: Nat,+child: S.Schedule,+ok: {valid(child,True{}) == True{} : Bool}) ->
  {valid(S.passes(n,child),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+n:
      +n = n
      %Equal.sym(Bool,valid(child,True{}),True{},ok) :
        {Bool.and(_,valid(S.passes(n,child),False{})) == True{} : Bool}
      passes(n,child,ok)

def schedule(depth: Nat,+links: Nat) ->
  {valid(S.schedule(depth,links),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n: passes(links,S.schedule(n,links),schedule(n,links))

def impossible(eq: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},eq) : B.Truth(_)
  Unit{}

def absurd(-A: Type,bad: Empty) -> A:
  match bad:

def both(a: Bool,b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==},ok)
    case False{}:
      absurd({False{} == True{} : Bool} & {b == True{} : Bool},impossible(ok))

def visit(head: G.Expr,rest: G.Expr) -> G.Expr:
  G.If{Q.gate0(),G.Let{9n,F.step(head,0n),
    G.Let{8n,G.Second{G.Name{9n}},
    G.Let{7n,G.First{G.First{G.Name{9n}}},
    G.Let{0n,G.Second{G.First{G.Name{9n}}},rest}}}},
    G.Pair{G.Name{7n},G.Name{0n}}}

def code(s: S.Schedule) -> G.Expr:
  match s:
    case S.Query{fields}: G.Block{Q.region0(code(fields))}
    case S.Visit{head,rest}: visit(code(head),code(rest))
    case _: G.Abort{}

def loop(n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,+same: {code(sub) == child : G.Expr}) ->
  {code(S.passes(n,sub)) == F.loop(n,links,child) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      %same : {visit(code(sub),code(S.passes(n,sub))) == visit(_,F.loop(n,links,child)) : G.Expr}
      %loop(n,links,sub,child,same) :
        {visit(code(sub),code(S.passes(n,sub))) == visit(code(sub),_) : G.Expr}
      {==}

def source(n: Nat,+links: Nat) -> {code(S.schedule(n,links)) == A.tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +fields = S.passes(links,S.schedule(n,links))
      +child = A.tree(n,links)
      %Equal.sym(G.Expr,A.tree(1n+n,links),G.Block{Q.region0(F.loop(links,links,child))},A.rejoin(links,child)) :
        {G.Block{Q.region0(code(fields))} == _ : G.Expr}
      %loop(links,links,S.schedule(n,links),child,source(n,links)) :
        {G.Block{Q.region0(code(fields))} == G.Block{Q.region0(_)} : G.Expr}
      {==}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def environment(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat, env: G.Env) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,input(xs,ys),env}}

def Query(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env ->
  {G.execute(code(plan),environment(xs,ys,i,env),p) ==
    D.value(xs,D.run(plan,p,xs,ys,D.At{i},D.Class0{})) : S.Value}

def Fields(+plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+a: D.Class -> @+env: G.Env ->
  @r: {G.lookup(env,0n) == input(xs,ys) : S.Value} ->
  @i: {G.lookup(env,8n) == D.index(at) : S.Value} ->
  @v: {G.lookup(env,7n) == S.word(D.size(a)) : S.Value} ->
  {G.execute(code(plan),env,p) == D.value(xs,D.run(plan,p,xs,ys,at,a)) : S.Value}

def Goal(query: Bool,plan: S.Schedule,p: S.Policy,xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: Query(plan,p,xs)
    case False{}: Fields(plan,p,xs)
