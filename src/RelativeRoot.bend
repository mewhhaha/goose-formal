import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionCacheSource.bend as Y
import ./RelativeAgree.bend as A
import ./RelativeCache.bend as C
import ./RelativeFrame.bend as F
import ./RelativeRule.bend as U
import ./RelativeSource.bend as P
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./StorageRule.bend as R

# cc_relative_fields at the top. The other relative proofs also serve a
# caller, so they do not mention this capture.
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
  {G.Block{P.tree(check,S.visits(S.member(G.lookup(env,0n),4n)),S.visits(S.member(G.lookup(env,0n),5n)))} ==
   G.prepare(G.Block{G.Ranked{0n,5n,4n,P.frame(check)}},env) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

# Compare the tree marker before substituting the two numeric budgets.
def prepare(+check: Bool,+actual: G.Expr,+env: G.Env,+links: Nat,+n: Nat,
            shape: {G.Block{G.Ranked{0n,5n,4n,P.frame(check)}} == actual : G.Expr},
            depth: {n == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
            length: {links == S.visits(S.member(G.lookup(env,0n),4n)) : Nat}) ->
  {G.Block{P.tree(check,links,n)} == G.prepare(actual,env) : G.Expr}:
  +y = S.visits(S.member(G.lookup(env,0n),4n))
  +goal : G.Expr = G.Block{P.tree(check,links,n)}
  %shape : {goal == G.prepare(_,env) : G.Expr}
  %expanded(check,env) : {goal == _ : G.Expr}
  %depth : {goal == G.Block{P.tree(check,y,_)} : G.Expr}
  %length : {goal == G.Block{P.tree(check,_,n)} : G.Expr}
  {==}

def entry(+check: Bool,+own: Bool,+actual: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+n: Nat,+s: S.Schedule,shape: {G.Block{G.Ranked{0n,5n,4n,P.frame(check)}} == actual : G.Expr},
          args: {F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{}) == env : G.Env},
          depth: {n == S.visits(S.member(G.lookup(env,0n),5n)) : Nat},
          length: {1n+S.rows(xs) == S.visits(S.member(G.lookup(env,0n),4n)) : Nat},
          plan: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},policy: {C.policy(check,p) == p : S.Policy},
          ok: H.Need(check,s,xs,ys,D.At{i})) ->
  {G.eval(actual,env,p) == X.value(xs,U.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}:
  +links : Nat = 1n+S.rows(xs)
  project(own,actual,env,p,P.tree(check,links,n),F.input(Y.input(xs,ys),S.word(i),S.bit(own),G.EmptyEnv{}),C.policy(check,p),xs,ys,i,s,
    prepare(check,actual,env,links,n,shape,depth,length),args,policy,P.execute(check,own,p,xs,ys,i,n,s,plan,G.EmptyEnv{},ok))

def source(+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,i,own),p) == U.result(own,p,xs,ys,i) : S.Value}:
  entry(False{},own,T.tree(),T.inputs(xs,ys,i,own),p,xs,ys,i,1n+S.rows(ys),R.plan(xs,ys),{==},{==},{==},{==},{==},{==},{==})

def checked(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,own),S.Exact{}) == U.result(own,S.Exact{},xs,ys,i) : S.Value}:
  entry(True{},own,K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i,own),S.Exact{},xs,ys,i,1n+S.rows(ys),R.plan(xs,ys),
    {==},{==},{==},{==},{==},{==},ok)

def model(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i,own) == U.result(own,S.Exact{},xs,ys,i) : S.Value}:
  A.query_result(own,xs,ys,i)
