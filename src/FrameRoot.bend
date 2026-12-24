import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./FrameRun.bend as N
import ./FrameSource.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./TailRule.bend as U

# cc_frame_size at the top, as the capture and the extractor have it.
def model(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == R.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}:
  Z.model(xs,ys,S.bits64(id))

# Compare the prepared syntax and the argument frame before evaluation.
def project(+p: S.Policy,+actual: G.Expr,+env: G.Env,+body: G.Expr,+scope: G.Env,+goal: S.Value,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},
            done: {G.execute(body,scope,p) == goal : S.Value}) ->
  {G.eval(actual,env,p) == goal : S.Value}:
  %syntax : {G.execute(_,env,p) == goal : S.Value}
  %args : {G.execute(body,_,p) == goal : S.Value}
  done

def source(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == R.result(U.Plain{p},xs,ys,S.bits64(id)) : S.Value}:
  project(p,T.tree(),T.inputs(xs,ys,id),F.tree(U.Plain{p},S.rows(ys),S.rows(xs),1n+S.rows(ys)),N.input(G.EmptyEnv{},xs,ys,S.bits64(id)),
    R.result(U.Plain{p},xs,ys,S.bits64(id)),{==},{==},
    N.moded(U.Plain{p},p,F.tree(U.Plain{p},S.rows(ys),S.rows(xs),1n+S.rows(ys)),N.input(G.EmptyEnv{},xs,ys,S.bits64(id)),R.result(U.Plain{p},xs,ys,S.bits64(id)),{==},
      N.execute(U.Plain{p},G.EmptyEnv{},xs,ys,S.bits64(id))))

def checked(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) == R.result(U.Checked{},xs,ys,S.bits64(id)) : S.Value}:
  project(S.Exact{},K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),F.tree(U.Checked{},S.rows(ys),S.rows(xs),1n+S.rows(ys)),N.input(G.EmptyEnv{},xs,ys,S.bits64(id)),
    R.result(U.Checked{},xs,ys,S.bits64(id)),{==},{==},
    N.moded(U.Checked{},S.Exact{},F.tree(U.Checked{},S.rows(ys),S.rows(xs),1n+S.rows(ys)),N.input(G.EmptyEnv{},xs,ys,S.bits64(id)),R.result(U.Checked{},xs,ys,S.bits64(id)),{==},
      N.execute(U.Checked{},G.EmptyEnv{},xs,ys,S.bits64(id))))
