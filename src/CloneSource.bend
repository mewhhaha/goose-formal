import Base
import ./Capture.bend as T
import ./CloneCalls.bend as B
import ./CloneGraph.bend as H
import ./CloneModelBranch.bend as A
import ./CloneModelVisit.bend as V
import ./CloneRule.bend as R
import ./CloneSourceCache.bend as C
import ./CloneSourceChoice.bend as Y
import ./CloneSourceFrame.bend as F
import ./CloneSourceVisit.bend as W
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as L
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The direct array child and the first member descend through the same
# query subtree. A sibling consumes only the remaining visit schedule.
def expand(+check: Bool,+image: G.Expr,s: S.Schedule,+g: V.Group) -> G.Expr:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      G.Block{F.region(check,18n,image,expand(check,image,sub,V.Tuples{}),
        expand(check,image,S.Visit{sub,tail},V.Structs{}),
        expand(check,image,S.Visit{sub,tail},V.Enums{}),
        expand(check,image,S.Visit{sub,tail},V.Tuples{}))}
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
   F.region(check,18n,B.image(check,depth,links),child,
     W.loop(V.Structs{},links,links,child),W.loop(V.Enums{},links,links,child),W.loop(V.Tuples{},links,links,child)) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

def tree(+check: Bool,+depth: Nat,+links: Nat,n: Nat) -> G.Expr:
  G.descend(n,links,G.resolve(frame(check),depth,links))

def rejoin(+check: Bool,+depth: Nat,+nodes: Nat,n: Nat) ->
  {expand(check,B.image(check,depth,1n+nodes),S.schedule(n,1n+nodes),V.Tuples{}) == tree(check,depth,1n+nodes,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +links : Nat = 1n+nodes
      +image = B.image(check,depth,links)
      +sub = S.schedule(n,links)
      +child = tree(check,depth,links,n)
      +same = rejoin(check,depth,nodes,n)
      +original = expand(check,image,sub,V.Tuples{})
      +a = expand(check,image,S.passes(links,sub),V.Structs{})
      +b = expand(check,image,S.passes(links,sub),V.Enums{})
      +c = expand(check,image,S.passes(links,sub),V.Tuples{})
      +u = W.loop(V.Structs{},links,links,child)
      +v = W.loop(V.Enums{},links,links,child)
      +w = W.loop(V.Tuples{},links,links,child)
      +goal : G.Expr = G.Block{F.region(check,18n,image,original,a,b,c)}
      %Equal.sym(G.Expr,G.plug(G.resolve(frame(check),depth,links),links,child),F.region(check,18n,image,child,u,v,w),
        plug(check,depth,links,child)) : {goal == G.Block{_} : G.Expr}
      %loop(check,image,V.Structs{},links,links,sub,child,same) :
        {goal == G.Block{F.region(check,18n,image,child,_,v,w)} : G.Expr}
      %loop(check,image,V.Enums{},links,links,sub,child,same) :
        {goal == G.Block{F.region(check,18n,image,child,a,_,w)} : G.Expr}
      %loop(check,image,V.Tuples{},links,links,sub,child,same) :
        {goal == G.Block{F.region(check,18n,image,child,a,b,_)} : G.Expr}
      %same : {goal == G.Block{F.region(check,18n,image,_,a,b,c)} : G.Expr}
      {==}

def code(+check: Bool,+s: S.Schedule,g: V.Group,xs: List<&2,List<&2,Nat>>,total: Nat) -> G.Expr:
  expand(check,B.image(check,1n+total,1n+S.rows(xs)),s,g)

def Goal(+check: Bool,+s: S.Schedule,query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  match query:
    case True{}: W.Call(check,s,code(check,s,V.Tuples{},xs,total),C.policy(check,p),xs,total)
    case False{}: W.Walk(check,s,code(check,s,g,xs,total),C.policy(check,p),g,xs,total)

def induction(+check: Bool,+s: S.Schedule,+query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +total: Nat,+valid: {L.valid(s,query) == True{} : Bool}) ->
  Goal(check,s,query,g,p,xs,total):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +d => +env => count => ok => {==}
    case S.Exhausted{} False{}: +ys => +j => +d => +env => r => c => v => clear => count => ok => {==}
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +child = L.head(a,b,L.both(a,b,valid))
      +fields : S.Schedule = S.Visit{sub,tail}
      Y.simulate(check,sub,tail,p,xs,total,code(check,sub,V.Tuples{},xs,total),
        code(check,fields,V.Structs{},xs,total),code(check,fields,V.Enums{},xs,total),code(check,fields,V.Tuples{},xs,total),
        induction(check,sub,True{},V.Tuples{},p,xs,total,child),
        induction(check,S.Visit{sub,tail},False{},V.Structs{},p,xs,total,valid),
        induction(check,S.Visit{sub,tail},False{},V.Enums{},p,xs,total,valid),
        induction(check,S.Visit{sub,tail},False{},V.Tuples{},p,xs,total,valid))
    case S.Query{S.NoChild{}} True{}: +ys => +i => +d => +env => count => ok => {==}
    case S.Query{S.Exhausted{}} True{}: +ys => +i => +d => +env => count => ok => {==}
    case S.Query{S.Query{t}} True{}: +ys => +i => +d => +env => count => ok => {==}
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      W.simulate(check,sub,tail,C.policy(check,p),g,xs,total,code(check,sub,V.Tuples{},xs,total),code(check,tail,g,xs,total),
        induction(check,sub,True{},V.Tuples{},p,xs,total,L.head(a,b,L.both(a,b,valid))),
        induction(check,tail,False{},g,p,xs,total,L.tail(a,b,L.both(a,b,valid))))
    case S.NoChild{} False{}: L.absurd(Goal(check,S.NoChild{},False{},g,p,xs,total),L.impossible(valid))
    case S.Exhausted{} True{}: L.absurd(Goal(check,S.Exhausted{},True{},g,p,xs,total),L.impossible(valid))
    case S.Query{fields} False{}: L.absurd(Goal(check,S.Query{fields},False{},g,p,xs,total),L.impossible(valid))
    case S.Visit{sub,tail} True{}: L.absurd(Goal(check,S.Visit{sub,tail},True{},g,p,xs,total),L.impossible(valid))

# Keep the recursion budget symbolic while relating the two unrollings.
def execute(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
            +n: Nat,+s: S.Schedule,eq: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},
            ok: H.Need(check,s,1n,xs,ys,D.At{i},d)) ->
  {G.execute(tree(check,1n+S.rows(ys),1n+S.rows(xs),n),
    W.input(A.receiver(xs,ys),S.word(i),S.word(d),G.EmptyEnv{}),C.policy(check,p)) ==
   X.value(xs,R.run(s,C.policy(check,p),1n,xs,ys,D.At{i},d)) : S.Value}:
  +eq = eq
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +frame = W.input(A.receiver(xs,ys),S.word(i),S.word(d),G.EmptyEnv{})
  +goal = X.value(xs,R.run(s,C.policy(check,p),1n,xs,ys,D.At{i},d))
  %rejoin(check,depth,S.rows(xs),n) :
    {G.execute(_,frame,C.policy(check,p)) == goal : S.Value}
  %Equal.sym(S.Schedule,S.schedule(n,links),s,eq) :
    {G.execute(code(check,_,V.Tuples{},xs,S.rows(ys)),frame,C.policy(check,p)) == goal : S.Value}
  induction(check,s,True{},V.Tuples{},p,xs,S.rows(ys),(%eq : {L.valid(_,True{}) == True{} : Bool}
    L.schedule(n,links)))(ys,i,d,G.EmptyEnv{},{==},ok)

# Compare syntax and argument bindings before evaluation. The checked
# execution therefore covers the full tree under the actual call rules.
def project(+actual: G.Expr,+env: G.Env,+p: S.Policy,+body: G.Expr,+scope: G.Env,+q: S.Policy,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+s: S.Schedule,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},
            policy: {q == p : S.Policy},done: {G.execute(body,scope,q) == X.value(xs,R.run(s,q,1n,xs,ys,D.At{i},d)) : S.Value}) ->
  {G.eval(actual,env,p) == X.value(xs,R.run(s,p,1n,xs,ys,D.At{i},d)) : S.Value}:
  %syntax : {G.execute(_,env,p) == X.value(xs,R.run(s,p,1n,xs,ys,D.At{i},d)) : S.Value}
  %args : {G.execute(body,_,p) == X.value(xs,R.run(s,p,1n,xs,ys,D.At{i},d)) : S.Value}
  %policy : {G.execute(body,scope,_) == X.value(xs,R.run(s,_,1n,xs,ys,D.At{i},d)) : S.Value}
  done

# Compare the depth-tree marker before substituting numeric budgets.
# This prevents conversion from evaluating a 66-level recursive tree.
def prepare(+check: Bool,+actual: G.Expr,+env: G.Env,+keys: Nat,+links: Nat,+n: Nat,
            shape: {G.Block{G.DepthTree{0n,5n,4n,frame(check)}} == actual : G.Expr},
            bound: {keys == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
            length: {links == S.visits(S.member(G.lookup(env,0n),4n)) : Nat},
            depth: {n == G.depth_budget(keys) : Nat}) ->
  {G.Block{tree(check,keys,links,n)} == G.prepare(actual,env) : G.Expr}:
  +x = S.visits(S.member(G.lookup(env,0n),5n))
  +y = S.visits(S.member(G.lookup(env,0n),4n))
  +goal : G.Expr = G.Block{tree(check,keys,links,n)}
  %shape : {goal == G.prepare(_,env) : G.Expr}
  %bound : {goal == G.Block{tree(check,_,y,G.depth_budget(_))} : G.Expr}
  %length : {goal == G.Block{tree(check,keys,_,G.depth_budget(keys))} : G.Expr}
  %depth : {goal == G.Block{tree(check,keys,links,_)} : G.Expr}
  {==}

def entry(+check: Bool,+actual: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+n: Nat,+s: S.Schedule,
          shape: {G.Block{G.DepthTree{0n,5n,4n,frame(check)}} == actual : G.Expr},
          args: {W.input(A.receiver(xs,ys),S.word(i),S.word(d),G.EmptyEnv{}) == env : G.Env},
          bound: {1n+S.rows(ys) == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
          length: {1n+S.rows(xs) == S.visits(S.member(G.lookup(env,0n),4n)) : Nat},
          depth: {n == G.depth_budget(1n+S.rows(ys)) : Nat},
          plan: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},
          policy: {C.policy(check,p) == p : S.Policy},ok: H.Need(check,s,1n,xs,ys,D.At{i},d)) ->
  {G.eval(actual,env,p) == X.value(xs,R.run(s,p,1n,xs,ys,D.At{i},d)) : S.Value}:
  +keys : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  project(actual,env,p,tree(check,keys,links,n),
    W.input(A.receiver(xs,ys),S.word(i),S.word(d),G.EmptyEnv{}),C.policy(check,p),xs,ys,i,d,s,
    prepare(check,actual,env,keys,links,n,shape,bound,length,depth),args,policy,execute(check,p,xs,ys,i,d,n,s,plan,ok))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,i,d),p) == R.result(p,xs,ys,S.bits64(i),S.bits64(d)) : S.Value}:
  entry(False{},T.tree(),T.inputs(xs,ys,i,d),p,xs,ys,S.bits64(i),S.bits64(d),S.clone_budget(S.rows(ys)),R.plan(xs,ys),
    {==},{==},{==},{==},{==},{==},{==},{==})

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
            ok: {H.allowed(xs,ys,S.bits64(i),S.bits64(d)) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,d),S.Exact{}) ==
   R.result(S.Exact{},xs,ys,S.bits64(i),S.bits64(d)) : S.Value}:
  entry(True{},K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,d),S.Exact{},xs,ys,S.bits64(i),S.bits64(d),
    S.clone_budget(S.rows(ys)),R.plan(xs,ys),{==},{==},{==},{==},{==},{==},{==},ok)
