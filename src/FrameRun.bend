import Base
import ./BINDINGS.bend as BND
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./FrameSource.bend as Z
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./TailRule.bend as U

# The query run on its own, as the checked function or below a caller.
def input(+outer: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> G.Env:
  G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),outer}}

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
   G.execute(F.expand(c,n,l,s,R.Owner{}),G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),env}},U.policy(c)) : S.Value}:
  {==}

def answered(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {C.value(xs,V.answer(F.Source{c,S.rows(ys),S.rows(xs)},S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,i)) == R.result(c,xs,ys,i) : S.Value}:
  {==}

def execute(+c: U.Mode,+outer: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(F.tree(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(outer,xs,ys,i),U.policy(c)) == R.result(c,xs,ys,i) : S.Value}:
  +m : F.Mode = F.Source{c,S.rows(ys),S.rows(xs)}
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  respelled(U.policy(c),F.expand(c,S.rows(ys),S.rows(xs),s,R.Owner{}),F.tree(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),
    G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),outer}},input(outer,xs,ys,i),C.value(xs,V.answer(m,s,xs,ys,i)),R.result(c,xs,ys,i),
    V.call(m,s,outer,xs,ys,S.word(i)),asked(c,S.rows(ys),S.rows(xs),s,outer,xs,ys,i),
    F.rejoin(c,S.rows(ys),S.rows(xs),1n+S.rows(ys)),{==},answered(c,xs,ys,i),
    Z.induction(m,s,True{},xs,Z.schedule(1n+S.rows(ys),S.rows(xs)))(ys,i,outer,{==}))

# The mode and the policy it stands for are compared as variables.
def moded(+c: U.Mode,+p: S.Policy,+body: G.Expr,+scope: G.Env,+goal: S.Value,same: {U.policy(c) == p : S.Policy},
          ran: {G.execute(body,scope,U.policy(c)) == goal : S.Value}) -> {G.execute(body,scope,p) == goal : S.Value}:
  %same : {G.execute(body,scope,_) == goal : S.Value}
  ran
