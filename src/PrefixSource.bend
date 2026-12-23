import Base
import ./Capture.bend as T
import ./ClonePlan.bend as L
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as O
import ./PrefixCache.bend as C
import ./PrefixFrame.bend as F
import ./PrefixGraph.bend as H
import ./PrefixNested.bend as M
import ./PrefixQuery.bend as A
import ./PrefixRule.bend as R
import ./PrefixVisit.bend as V
import ./RegionCacheSource.bend as Y
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# A later member consumes the rest of the visit schedule. The nested
# queries keep the extents of the tables at the root.
def expand(+check: Bool,+depth: Nat,+links: Nat,s: S.Schedule) -> G.Expr:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      G.Block{F.region(check,14n,M.sizing(check,depth,links),expand(check,depth,links,S.Visit{sub,tail}))}
    case S.Visit{sub,rest}:
      F.visit(M.sizing(check,depth,links),M.imaging(check,depth,links),expand(check,depth,links,sub),expand(check,depth,links,rest))
    case _: G.Abort{}

# One unrolled scan, with the two nested queries opaque.
def loop(+check: Bool,+depth: Nat,+links: Nat,+n: Nat,+sub: S.Schedule,+child: G.Expr,
         +same: {expand(check,depth,links,sub) == child : G.Expr}) ->
  {expand(check,depth,links,S.passes(n,sub)) == F.loop(n,M.sizing(check,depth,links),M.imaging(check,depth,links),child) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +size = M.sizing(check,depth,links)
      +image = M.imaging(check,depth,links)
      +head = expand(check,depth,links,sub)
      +rest = expand(check,depth,links,S.passes(n,sub))
      +goal = F.loop(1n+n,size,image,child)
      %Equal.sym(G.Expr,head,child,same) : {F.visit(size,image,_,rest) == goal : G.Expr}
      %Equal.sym(G.Expr,rest,F.loop(n,size,image,child),loop(check,depth,links,n,sub,child,same)) :
        {F.visit(size,image,child,_) == goal : G.Expr}
      {==}

def frame(check: Bool) -> G.Expr:
  +body = T.region0(T.fold0())
  Bool.pick(G.Expr,check,K.enforce(body,Q.rules()),body)

def plug(+check: Bool,+depth: Nat,+links: Nat,+child: G.Expr) ->
  {G.plug(G.resolve(frame(check),depth,links),links,child) ==
   F.region(check,14n,M.sizing(check,depth,links),F.loop(links,M.sizing(check,depth,links),M.imaging(check,depth,links),child)) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

def tree(+check: Bool,+depth: Nat,+links: Nat,n: Nat) -> G.Expr:
  G.descend(n,links,G.resolve(frame(check),depth,links))

def rejoin(+check: Bool,+depth: Nat,+nodes: Nat,n: Nat) ->
  {expand(check,depth,1n+nodes,S.schedule(n,1n+nodes)) == tree(check,depth,1n+nodes,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +links : Nat = 1n+nodes
      +sub = S.schedule(n,links)
      +child = tree(check,depth,links,n)
      +size = M.sizing(check,depth,links)
      +image = M.imaging(check,depth,links)
      +a = expand(check,depth,links,S.passes(links,sub))
      +goal : G.Expr = G.Block{F.region(check,14n,size,a)}
      %Equal.sym(G.Expr,G.plug(G.resolve(frame(check),depth,links),links,child),F.region(check,14n,size,F.loop(links,size,image,child)),
        plug(check,depth,links,child)) : {goal == G.Block{_} : G.Expr}
      %loop(check,depth,links,links,sub,child,rejoin(check,depth,nodes,n)) : {goal == G.Block{F.region(check,14n,size,_)} : G.Expr}
      {==}

def Goal(+check: Bool,+s: S.Schedule,query: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  match query:
    case True{}: V.Call(check,s,expand(check,1n+total,1n+S.rows(xs),s),C.policy(check,p),xs,total)
    case False{}: V.Walk(check,s,expand(check,1n+total,1n+S.rows(xs),s),C.policy(check,p),xs,total)

def induction(+check: Bool,+s: S.Schedule,+query: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat,
              +valid: {L.valid(s,query) == True{} : Bool}) -> Goal(check,s,query,p,xs,total):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +env => count => ok => {==}
    case S.Exhausted{} False{}: +ys => +j => +env => r => c => clear => count => ok => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      A.simulate(check,sub,tail,p,xs,total,expand(check,1n+total,1n+S.rows(xs),S.Visit{sub,tail}),
        induction(check,S.Visit{sub,tail},False{},p,xs,total,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => +env => count => ok => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => +env => count => ok => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => +env => count => ok => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +n : Nat = 1n+S.rows(xs)
      V.simulate(check,sub,tail,p,xs,total,expand(check,1n+total,n,sub),expand(check,1n+total,n,tail),
        O.head(a,b,O.both(a,b,valid)),
        induction(check,sub,True{},p,xs,total,O.head(a,b,O.both(a,b,valid))),
        induction(check,tail,False{},p,xs,total,O.tail(a,b,O.both(a,b,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(check,S.NoChild{},False{},p,xs,total),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(check,S.Exhausted{},True{},p,xs,total),O.impossible(valid))
    case S.Query{fields} False{}: O.absurd(Goal(check,S.Query{fields},False{},p,xs,total),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(check,S.Visit{sub,tail},True{},p,xs,total),O.impossible(valid))

# Keep both extents symbolic while relating the two unrollings.
def execute(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+total: Nat,
            +n: Nat,+s: S.Schedule,+eq: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},count: {S.rows(ys) == total : Nat},
            ok: H.Holds(check,H.permitted(s,xs,ys,i))) ->
  {G.execute(tree(check,1n+total,1n+S.rows(xs),n),F.input(Y.input(xs,ys),S.word(i),G.EmptyEnv{}),C.policy(check,p)) ==
   X.value(xs,R.run(s,C.policy(check,p),xs,ys,D.At{i})) : S.Value}:
  +frame = F.input(Y.input(xs,ys),S.word(i),G.EmptyEnv{})
  +goal = X.value(xs,R.run(s,C.policy(check,p),xs,ys,D.At{i}))
  %rejoin(check,1n+total,S.rows(xs),n) : {G.execute(_,frame,C.policy(check,p)) == goal : S.Value}
  %Equal.sym(S.Schedule,S.schedule(n,1n+S.rows(xs)),s,eq) :
    {G.execute(expand(check,1n+total,1n+S.rows(xs),_),frame,C.policy(check,p)) == goal : S.Value}
  induction(check,s,True{},p,xs,total,(%eq : {L.valid(_,True{}) == True{} : Bool} L.schedule(n,S.rows(xs))))(ys,i,G.EmptyEnv{},count,ok)

# Compare syntax and argument bindings before evaluation. The checked
# execution therefore covers the full tree under the actual call rules.
def project(+actual: G.Expr,+env: G.Env,+p: S.Policy,+body: G.Expr,+scope: G.Env,+q: S.Policy,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+s: S.Schedule,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},policy: {q == p : S.Policy},
            done: {G.execute(body,scope,q) == X.value(xs,R.run(s,q,xs,ys,D.At{i})) : S.Value}) ->
  {G.eval(actual,env,p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}:
  %syntax : {G.execute(_,env,p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}
  %args : {G.execute(body,_,p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}
  %policy : {G.execute(body,scope,_) == X.value(xs,R.run(s,_,xs,ys,D.At{i})) : S.Value}
  done

def expanded(+check: Bool,+env: G.Env) ->
  {G.Block{tree(check,S.visits(S.member(G.lookup(env,0n),5n)),S.visits(S.member(G.lookup(env,0n),4n)),S.visits(S.member(G.lookup(env,0n),5n)))} ==
   G.prepare(G.Block{G.RankedTree{0n,5n,4n,frame(check)}},env) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

# Compare the tree marker before substituting the two numeric budgets.
def prepare(+check: Bool,+actual: G.Expr,+env: G.Env,+links: Nat,+n: Nat,
            shape: {G.Block{G.RankedTree{0n,5n,4n,frame(check)}} == actual : G.Expr},
            depth: {n == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
            length: {links == S.visits(S.member(G.lookup(env,0n),4n)) : Nat}) ->
  {G.Block{tree(check,n,links,n)} == G.prepare(actual,env) : G.Expr}:
  +y = S.visits(S.member(G.lookup(env,0n),4n))
  +goal : G.Expr = G.Block{tree(check,n,links,n)}
  %shape : {goal == G.prepare(_,env) : G.Expr}
  %expanded(check,env) : {goal == _ : G.Expr}
  %depth : {goal == G.Block{tree(check,_,y,_)} : G.Expr}
  %length : {goal == G.Block{tree(check,n,_,n)} : G.Expr}
  {==}

def entry(+check: Bool,+actual: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+total: Nat,+s: S.Schedule,shape: {G.Block{G.RankedTree{0n,5n,4n,frame(check)}} == actual : G.Expr},
          args: {F.input(Y.input(xs,ys),S.word(i),G.EmptyEnv{}) == env : G.Env},
          depth: {1n+total == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
          length: {1n+S.rows(xs) == S.visits(S.member(G.lookup(env,0n),4n)) : Nat},
          plan: {S.schedule(1n+total,1n+S.rows(xs)) == s : S.Schedule},policy: {C.policy(check,p) == p : S.Policy},
          count: {S.rows(ys) == total : Nat},ok: H.Holds(check,H.permitted(s,xs,ys,i))) ->
  {G.eval(actual,env,p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}:
  +n : Nat = 1n+total
  +links : Nat = 1n+S.rows(xs)
  project(actual,env,p,tree(check,n,links,n),F.input(Y.input(xs,ys),S.word(i),G.EmptyEnv{}),C.policy(check,p),xs,ys,i,s,
    prepare(check,actual,env,links,n,shape,depth,length),args,policy,execute(check,p,xs,ys,i,total,n,s,plan,count,ok))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,i),p) == R.result(p,xs,ys,S.bits64(i)) : S.Value}:
  entry(False{},T.tree(),T.inputs(xs,ys,i),p,xs,ys,S.bits64(i),S.rows(ys),R.plan(xs,ys),{==},{==},{==},{==},{==},{==},{==},{==})

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,S.bits64(i)) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{}) == R.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  entry(True{},K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{},xs,ys,S.bits64(i),S.rows(ys),R.plan(xs,ys),
    {==},{==},{==},{==},{==},{==},{==},ok)
