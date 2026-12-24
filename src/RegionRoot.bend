import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Model.bend as M
import ./RegionCalls.bend as B
import ./RegionModel.bend as P
import ./RegionRule.bend as R
import ./RegionSource.bend as Z
import ./RegionVisit.bend as V
import ./RegionVisitSource.bend as W
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# cc_region_width at the top. The other region proofs also serve a caller,
# so they do not mention this capture.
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
  project(T.tree(),T.inputs(xs,ys,i),p,Z.tree(False{},d,n,d),
    W.input(V.receiver(xs,ys),S.word(j),G.EmptyEnv{}),B.policy(False{},p),xs,ys,j,
    {==},{==},{==},Z.execute(False{},p,xs,ys,j,G.EmptyEnv{},{==}))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: W.Need(True{},S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,D.At{S.bits64(i)})) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{}) == R.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +j = S.bits64(i)
  project(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,i),S.Exact{},Z.tree(True{},d,n,d),
    W.input(V.receiver(xs,ys),S.word(j),G.EmptyEnv{}),B.policy(True{},S.Exact{}),xs,ys,j,
    {==},{==},{==},Z.execute(True{},S.Exact{},xs,ys,j,G.EmptyEnv{},ok))

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == R.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  P.query(xs,ys,S.bits64(i))
