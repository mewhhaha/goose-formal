import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./RegionCache.bend as C
import ./RegionCalls.bend as B
import ./RegionRule.bend as R
import ./RegionSourceFrame.bend as A
import ./RegionVisit.bend as V
import ./RegionVisitSource.bend as W
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# Use precisely the same depth for the nested query in all recursive
# copies. Its entry theorem uses the preserved number of rows.
def expand(+check: Bool,+image: G.Expr,s: S.Schedule,+g: V.Group) -> G.Expr:
  match s:
    case S.Query{+fields}:
      G.Block{A.region(image,A.prepare(check),expand(check,image,fields,V.Structs{}),
        expand(check,image,fields,V.Tuples{}),expand(check,image,fields,V.Enums{}))}
    case S.Visit{sub,rest}:
      W.visit(g,expand(check,image,sub,V.Tuples{}),expand(check,image,rest,g))
    case _: G.Abort{}

def unroll(+g: V.Group,+n: Nat,+links: Nat,+child: G.Expr) ->
  {W.visit(g,child,W.loop(g,n,links,child)) == W.loop(g,1n+n,links,child) : G.Expr}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def empty(+g: V.Group,+links: Nat,+child: G.Expr) ->
  {G.Abort{} == W.loop(g,0n,links,child) : G.Expr}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def loop(+check: Bool,+image: G.Expr,+g: V.Group,+n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,
         +same: {expand(check,image,sub,V.Tuples{}) == child : G.Expr}) ->
  {expand(check,image,S.passes(n,sub),g) == W.loop(g,n,links,child) : G.Expr}:
  match n:
    case 0n: empty(g,links,child)
    case 1n++n:
      +head = expand(check,image,sub,V.Tuples{})
      +rest = expand(check,image,S.passes(n,sub),g)
      +goal = W.loop(g,1n+n,links,child)
      %Equal.sym(G.Expr,head,child,same) : {W.visit(g,_,rest) == goal : G.Expr}
      %Equal.sym(G.Expr,rest,W.loop(g,n,links,child),loop(check,image,g,n,links,sub,child,same)) :
        {W.visit(g,child,_) == goal : G.Expr}
      unroll(g,n,links,child)

def frame(check: Bool) -> G.Expr:
  +body = T.region0(T.fold0a(),T.fold0b(),T.fold0c())
  Bool.pick(G.Expr,check,K.enforce(body,Q.rules()),body)

def plug(+check: Bool,+depth: Nat,+links: Nat,+child: G.Expr) ->
  {G.plug(G.resolve(frame(check),depth,links),links,child) ==
   A.region(B.image(check,depth,links),A.prepare(check),
     W.loop(V.Structs{},links,links,child),W.loop(V.Tuples{},links,links,child),W.loop(V.Enums{},links,links,child)) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

def tree(+check: Bool,+depth: Nat,+links: Nat,n: Nat) -> G.Expr:
  G.descend(n,links,G.resolve(frame(check),depth,links))

def rejoin(+check: Bool,+depth: Nat,+links: Nat,n: Nat) ->
  {expand(check,B.image(check,depth,links),S.schedule(n,links),V.Tuples{}) == tree(check,depth,links,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +image = B.image(check,depth,links)
      +prepare = A.prepare(check)
      +sub = S.schedule(n,links)
      +child = tree(check,depth,links,n)
      +same = rejoin(check,depth,links,n)
      +a = expand(check,image,S.passes(links,sub),V.Structs{})
      +b = expand(check,image,S.passes(links,sub),V.Tuples{})
      +c = expand(check,image,S.passes(links,sub),V.Enums{})
      +u = W.loop(V.Structs{},links,links,child)
      +v = W.loop(V.Tuples{},links,links,child)
      +w = W.loop(V.Enums{},links,links,child)
      +goal : G.Expr = G.Block{A.region(image,prepare,a,b,c)}
      %Equal.sym(G.Expr,G.plug(G.resolve(frame(check),depth,links),links,child),A.region(image,prepare,u,v,w),
        plug(check,depth,links,child)) : {goal == G.Block{_} : G.Expr}
      %loop(check,image,V.Structs{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,_,v,w)} : G.Expr}
      %loop(check,image,V.Tuples{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,a,_,w)} : G.Expr}
      %loop(check,image,V.Enums{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,a,b,_)} : G.Expr}
      {==}

def code(+check: Bool,+s: S.Schedule,g: V.Group,xs: List<&2,List<&2,Nat>>,total: Nat) -> G.Expr:
  expand(check,B.image(check,1n+total,1n+S.rows(xs)),s,g)

def Goal(+check: Bool,+s: S.Schedule,query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  match query:
    case True{}: W.Call(check,s,code(check,s,V.Tuples{},xs,total),B.policy(check,p),xs,total)
    case False{}: W.Walk(check,s,code(check,s,g,xs,total),B.policy(check,p),g,xs,total)

def induction(+check: Bool,+s: S.Schedule,+query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +total: Nat,+valid: {L.valid(s,query) == True{} : Bool}) ->
  Goal(check,s,query,g,p,xs,total):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +env => count => ok => {==}
    case S.Exhausted{} False{}: +ys => +j => +a => +env => r => c => v => count => ok => {==}
    case S.Query{+fields} True{}:
      B.simulate(check,fields,code(check,fields,V.Structs{},xs,total),code(check,fields,V.Tuples{},xs,total),
        code(check,fields,V.Enums{},xs,total),p,xs,total,
        induction(check,fields,False{},V.Structs{},p,xs,total,valid),
        induction(check,fields,False{},V.Tuples{},p,xs,total,valid),
        induction(check,fields,False{},V.Enums{},p,xs,total,valid))
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      W.simulate(check,sub,tail,B.policy(check,p),g,xs,total,code(check,sub,V.Tuples{},xs,total),code(check,tail,g,xs,total),
        induction(check,sub,True{},V.Tuples{},p,xs,total,L.head(a,b,L.both(a,b,valid))),
        induction(check,tail,False{},g,p,xs,total,L.tail(a,b,L.both(a,b,valid))))
    case S.NoChild{} False{}: L.absurd(Goal(check,S.NoChild{},False{},g,p,xs,total),L.impossible(valid))
    case S.Exhausted{} True{}: L.absurd(Goal(check,S.Exhausted{},True{},g,p,xs,total),L.impossible(valid))
    case S.Query{fields} False{}: L.absurd(Goal(check,S.Query{fields},False{},g,p,xs,total),L.impossible(valid))
    case S.Visit{sub,tail} True{}: L.absurd(Goal(check,S.Visit{sub,tail},True{},g,p,xs,total),L.impossible(valid))

def execute(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: W.Need(check,S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,D.At{i})) ->
  {G.execute(tree(check,1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),
    W.input(V.receiver(xs,ys),S.word(i),G.EmptyEnv{}),B.policy(check,p)) ==
   R.result(B.policy(check,p),xs,ys,i) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  %rejoin(check,depth,links,depth) :
    {G.execute(_,W.input(V.receiver(xs,ys),S.word(i),G.EmptyEnv{}),B.policy(check,p)) ==
       R.result(B.policy(check,p),xs,ys,i) : S.Value}
  induction(check,S.schedule(depth,links),True{},V.Tuples{},p,xs,S.rows(ys),L.schedule(depth,links))(ys,i,G.EmptyEnv{},{==},ok)

# Compare the prepared syntax and the argument frame before evaluation.
# Direct conversion at S.Value would unfold all three nested programs.
def project(+actual: G.Expr,+env: G.Env,+p: S.Policy,+body: G.Expr,+scope: G.Env,+q: S.Policy,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},
            policy: {q == p : S.Policy},done: {G.execute(body,scope,q) == R.result(q,xs,ys,i) : S.Value}) ->
  {G.eval(actual,env,p) == R.result(p,xs,ys,i) : S.Value}:
  %syntax : {G.execute(_,env,p) == R.result(p,xs,ys,i) : S.Value}
  %args : {G.execute(body,_,p) == R.result(p,xs,ys,i) : S.Value}
  %policy : {G.execute(body,scope,_) == R.result(_,xs,ys,i) : S.Value}
  done

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,i),p) == R.result(p,xs,ys,S.bits64(i)) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +j = S.bits64(i)
  project(T.tree(),T.inputs(xs,ys,i),p,tree(False{},d,n,d),
    W.input(V.receiver(xs,ys),S.word(j),G.EmptyEnv{}),B.policy(False{},p),xs,ys,j,
    {==},{==},{==},execute(False{},p,xs,ys,j,{==}))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: W.Need(True{},S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,D.At{S.bits64(i)})) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{}) == R.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +j = S.bits64(i)
  project(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{},tree(True{},d,n,d),
    W.input(V.receiver(xs,ys),S.word(j),G.EmptyEnv{}),B.policy(True{},S.Exact{}),xs,ys,j,
    {==},{==},{==},execute(True{},S.Exact{},xs,ys,j,ok))
