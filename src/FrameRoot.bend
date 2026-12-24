import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./FrameCode.bend as F
import ./FrameNested.bend as J
import ./FrameRule.bend as R
import ./FrameSource.bend as Z
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./Model.bend as M
import ./RegionCache.bend as C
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

def input(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,V.receiver(xs,ys),G.EmptyEnv{}}}

# The induction spells its code, scope and answer in its own way.
def respelled(+p: S.Policy,+from: G.Expr,+to: G.Expr,+near: G.Env,+far: G.Env,+old: S.Value,+new: S.Value,+all: S.Value,
              asks: {all == G.execute(from,near,p) : S.Value},code: {from == to : G.Expr},scope: {near == far : G.Env},
              answer: {old == new : S.Value},ran: {all == old : S.Value}) -> {G.execute(to,far,p) == new : S.Value}:
  %code : {G.execute(_,far,p) == new : S.Value}
  %scope : {G.execute(from,_,p) == new : S.Value}
  %asks : {_ == new : S.Value}
  %answer : {all == _ : S.Value}
  ran

# Both arguments are values already.
def asked(+c: U.Mode,+n: Nat,+l: Nat,+s: S.Schedule,+env: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {V.call(F.Source{c,n,l},s,env,xs,ys,S.word(i)) ==
   G.execute(F.expand(c,n,l,s,R.Owner{}),G.Bind{1n,S.word(i),G.Bind{0n,V.receiver(xs,ys),env}},U.policy(c)) : S.Value}:
  {==}

def answered(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {C.value(xs,V.answer(F.Source{c,S.rows(ys),S.rows(xs)},S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,i)) == R.result(c,xs,ys,i) : S.Value}:
  {==}

def execute(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(F.tree(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,i),U.policy(c)) == R.result(c,xs,ys,i) : S.Value}:
  +m : F.Mode = F.Source{c,S.rows(ys),S.rows(xs)}
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  respelled(U.policy(c),F.expand(c,S.rows(ys),S.rows(xs),s,R.Owner{}),F.tree(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),
    G.Bind{1n,S.word(i),G.Bind{0n,V.receiver(xs,ys),G.EmptyEnv{}}},input(xs,ys,i),C.value(xs,V.answer(m,s,xs,ys,i)),R.result(c,xs,ys,i),
    V.call(m,s,G.EmptyEnv{},xs,ys,S.word(i)),asked(c,S.rows(ys),S.rows(xs),s,G.EmptyEnv{},xs,ys,i),
    F.rejoin(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),{==},answered(c,xs,ys,i),
    Z.induction(m,s,True{},xs,Z.schedule(1n+S.rows(ys),S.rows(xs)))(ys,i,G.EmptyEnv{},{==}))

# The mode and the policy it stands for are compared as variables.
def moded(+c: U.Mode,+p: S.Policy,+body: G.Expr,+scope: G.Env,+goal: S.Value,same: {U.policy(c) == p : S.Policy},
          ran: {G.execute(body,scope,U.policy(c)) == goal : S.Value}) -> {G.execute(body,scope,p) == goal : S.Value}:
  %same : {G.execute(body,scope,_) == goal : S.Value}
  ran

def source(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == R.result(U.Plain{p},xs,ys,S.bits64(id)) : S.Value}:
  project(p,T.tree(),T.inputs(xs,ys,id),F.tree(U.Plain{p},S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,S.bits64(id)),
    R.result(U.Plain{p},xs,ys,S.bits64(id)),{==},{==},
    moded(U.Plain{p},p,F.tree(U.Plain{p},S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,S.bits64(id)),R.result(U.Plain{p},xs,ys,S.bits64(id)),{==},
      execute(U.Plain{p},xs,ys,S.bits64(id))))

def checked(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) == R.result(U.Checked{},xs,ys,S.bits64(id)) : S.Value}:
  project(S.Exact{},K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),F.tree(U.Checked{},S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,S.bits64(id)),
    R.result(U.Checked{},xs,ys,S.bits64(id)),{==},{==},
    moded(U.Checked{},S.Exact{},F.tree(U.Checked{},S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,S.bits64(id)),R.result(U.Checked{},xs,ys,S.bits64(id)),{==},
      execute(U.Checked{},xs,ys,S.bits64(id))))
