import Base
import ./Capture.bend as T
import ./ClonePlan.bend as L
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as O
import ./RegionCacheSource.bend as Y
import ./RelativeCache.bend as C
import ./RelativeFrame.bend as F
import ./RelativeQuery.bend as A
import ./RelativeRule.bend as U
import ./RelativeVisit.bend as V
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./StorageRule.bend as R

# An array element and the first field descend through the same subtree.
# A sibling only consumes the rest of the visit schedule.
def expand(+check: Bool,s: S.Schedule) -> G.Expr:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      G.Block{F.region(check,expand(check,sub),expand(check,S.Visit{sub,tail}))}
    case S.Visit{sub,rest}: F.visit(expand(check,sub),expand(check,rest))
    case _: G.Abort{}

def loop(+check: Bool,+n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,+same: {expand(check,sub) == child : G.Expr}) ->
  {expand(check,S.passes(n,sub)) == F.loop(n,links,child) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +head = expand(check,sub)
      +rest = expand(check,S.passes(n,sub))
      +goal = F.loop(1n+n,links,child)
      %Equal.sym(G.Expr,head,child,same) : {F.visit(_,rest) == goal : G.Expr}
      %Equal.sym(G.Expr,rest,F.loop(n,links,child),loop(check,n,links,sub,child,same)) : {F.visit(child,_) == goal : G.Expr}
      {==}

def frame(check: Bool) -> G.Expr:
  +body = T.region0(T.fold0())
  Bool.pick(G.Expr,check,K.enforce(body,Q.rules()),body)

def plug(+check: Bool,+links: Nat,+child: G.Expr) ->
  {G.plug(frame(check),links,child) == F.region(check,child,F.loop(links,links,child)) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

def tree(+check: Bool,+links: Nat,n: Nat) -> G.Expr:
  G.descend(n,links,frame(check))

def rejoin(+check: Bool,+nodes: Nat,n: Nat) ->
  {expand(check,S.schedule(n,1n+nodes)) == tree(check,1n+nodes,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +links : Nat = 1n+nodes
      +sub = S.schedule(n,links)
      +child = tree(check,links,n)
      +same = rejoin(check,nodes,n)
      +original = expand(check,sub)
      +a = expand(check,S.passes(links,sub))
      +goal : G.Expr = G.Block{F.region(check,original,a)}
      %Equal.sym(G.Expr,G.plug(frame(check),links,child),F.region(check,child,F.loop(links,links,child)),
        plug(check,links,child)) : {goal == G.Block{_} : G.Expr}
      %loop(check,links,links,sub,child,same) : {goal == G.Block{F.region(check,child,_)} : G.Expr}
      %same : {goal == G.Block{F.region(check,_,a)} : G.Expr}
      {==}

def Goal(+check: Bool,+s: S.Schedule,query: Bool,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: V.Call(check,s,expand(check,s),own,C.policy(check,p),xs)
    case False{}: V.Walk(check,s,expand(check,s),own,C.policy(check,p),xs)

def induction(+check: Bool,+s: S.Schedule,+query: Bool,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +valid: {L.valid(s,query) == True{} : Bool}) -> Goal(check,s,query,own,p,xs):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +env => ok => {==}
    case S.Exhausted{} False{}: +ys => +at => +i => +tuple => +env => r => o => v => c => clear => row => ok => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      A.simulate(check,sub,tail,own,p,xs,expand(check,sub),expand(check,S.Visit{sub,tail}),
        induction(check,sub,True{},own,p,xs,O.head(a,b,O.both(a,b,valid))),
        induction(check,S.Visit{sub,tail},False{},own,p,xs,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => +env => ok => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => +env => ok => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => +env => ok => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      V.simulate(check,sub,tail,own,C.policy(check,p),xs,expand(check,sub),expand(check,tail),
        induction(check,sub,True{},own,p,xs,O.head(a,b,O.both(a,b,valid))),
        induction(check,tail,False{},own,p,xs,O.tail(a,b,O.both(a,b,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(check,S.NoChild{},False{},own,p,xs),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(check,S.Exhausted{},True{},own,p,xs),O.impossible(valid))
    case S.Query{fields} False{}: O.absurd(Goal(check,S.Query{fields},False{},own,p,xs),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(check,S.Visit{sub,tail},True{},own,p,xs),O.impossible(valid))

# Keep the recursion budget symbolic while relating the two unrollings.
def execute(+check: Bool,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +n: Nat,+s: S.Schedule,+eq: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},ok: H.Need(check,s,xs,ys,D.At{i})) ->
  {G.execute(tree(check,1n+S.rows(xs),n),F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{}),C.policy(check,p)) ==
   X.value(xs,U.run(s,own,C.policy(check,p),False{},xs,ys,D.At{i})) : S.Value}:
  +frame = F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{})
  +goal = X.value(xs,U.run(s,own,C.policy(check,p),False{},xs,ys,D.At{i}))
  %rejoin(check,S.rows(xs),n) : {G.execute(_,frame,C.policy(check,p)) == goal : S.Value}
  %Equal.sym(S.Schedule,S.schedule(n,1n+S.rows(xs)),s,eq) : {G.execute(expand(check,_),frame,C.policy(check,p)) == goal : S.Value}
  induction(check,s,True{},own,p,xs,(%eq : {L.valid(_,True{}) == True{} : Bool} L.schedule(n,S.rows(xs))))(ys,i,G.EmptyEnv{},ok)

# Compare syntax and argument bindings before evaluation. The checked
# execution therefore covers the full tree under the actual call rules.
def project(+own: Bool,+actual: G.Expr,+env: G.Env,+p: S.Policy,+body: G.Expr,+scope: G.Env,+q: S.Policy,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+s: S.Schedule,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},policy: {q == p : S.Policy},
            done: {G.execute(body,scope,q) == X.value(xs,U.run(s,own,q,False{},xs,ys,D.At{i})) : S.Value}) ->
  {G.eval(actual,env,p) == X.value(xs,U.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}:
  %syntax : {G.execute(_,env,p) == X.value(xs,U.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}
  %args : {G.execute(body,_,p) == X.value(xs,U.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}
  %policy : {G.execute(body,scope,_) == X.value(xs,U.run(s,own,_,False{},xs,ys,D.At{i})) : S.Value}
  done

def expanded(+check: Bool,+env: G.Env) ->
  {G.Block{tree(check,S.visits(S.member(G.lookup(env,0n),4n)),S.visits(S.member(G.lookup(env,0n),5n)))} ==
   G.prepare(G.Block{G.Ranked{0n,5n,4n,frame(check)}},env) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

# Compare the tree marker before substituting the two numeric budgets.
def prepare(+check: Bool,+actual: G.Expr,+env: G.Env,+links: Nat,+n: Nat,
            shape: {G.Block{G.Ranked{0n,5n,4n,frame(check)}} == actual : G.Expr},
            depth: {n == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
            length: {links == S.visits(S.member(G.lookup(env,0n),4n)) : Nat}) ->
  {G.Block{tree(check,links,n)} == G.prepare(actual,env) : G.Expr}:
  +y = S.visits(S.member(G.lookup(env,0n),4n))
  +goal : G.Expr = G.Block{tree(check,links,n)}
  %shape : {goal == G.prepare(_,env) : G.Expr}
  %expanded(check,env) : {goal == _ : G.Expr}
  %depth : {goal == G.Block{tree(check,y,_)} : G.Expr}
  %length : {goal == G.Block{tree(check,_,n)} : G.Expr}
  {==}

def entry(+check: Bool,+own: Bool,+actual: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+n: Nat,+s: S.Schedule,shape: {G.Block{G.Ranked{0n,5n,4n,frame(check)}} == actual : G.Expr},
          args: {F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{}) == env : G.Env},
          depth: {n == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
          length: {1n+S.rows(xs) == S.visits(S.member(G.lookup(env,0n),4n)) : Nat},
          plan: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},policy: {C.policy(check,p) == p : S.Policy},
          ok: H.Need(check,s,xs,ys,D.At{i})) ->
  {G.eval(actual,env,p) == X.value(xs,U.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}:
  +links : Nat = 1n+S.rows(xs)
  project(own,actual,env,p,tree(check,links,n),F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{}),C.policy(check,p),xs,ys,i,s,
    prepare(check,actual,env,links,n,shape,depth,length),args,policy,execute(check,own,p,xs,ys,i,n,s,plan,ok))

def source(+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,i,own),p) == U.result(own,p,xs,ys,i) : S.Value}:
  entry(False{},own,T.tree(),T.inputs(xs,ys,i,own),p,xs,ys,i,1n+S.rows(ys),R.plan(xs,ys),{==},{==},{==},{==},{==},{==},{==})

def checked(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,own),S.Exact{}) == U.result(own,S.Exact{},xs,ys,i) : S.Value}:
  entry(True{},own,K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,own),S.Exact{},xs,ys,i,1n+S.rows(ys),R.plan(xs,ys),
    {==},{==},{==},{==},{==},{==},ok)
