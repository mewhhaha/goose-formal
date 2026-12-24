import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionCacheSource.bend as Y
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./TailMemo.bend as T
import ./TailNested.bend as N
import ./TailPlain.bend as P
import ./TailRun.bend as R
import ./TailRule.bend as U
import ./TailSafety.bend as F
import ./TailGraph.bend as H
import ./TailTotal.bend as V

def same(+n: Nat) -> {n == Nat.sub(n,0n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+m: {==}

# The budget is a plain row count, so the entry stays folded here.
def model(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == U.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}:
  %same(S.rows(ys)) : {M.query0(_,24n,Y.input(xs,ys),S.word64(id)) == U.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}
  N.model(S.rows(ys),24n,{==},xs)(ys,S.bits64(id))

# Compare syntax and argument bindings before evaluation, so that the
# checked execution covers the full tree under the actual call rules. The
# policy keeps one spelling on that tree.
def project(+check: U.Mode,+p: S.Policy,+actual: G.Expr,+env: G.Env,+body: G.Expr,+scope: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
            syntax: {G.Block{body} == G.prepare(actual,env) : G.Expr},args: {scope == env : G.Env},
            fit: {U.policy(check) == p : S.Policy},done: {G.execute(body,scope,U.policy(check)) == U.result(check,xs,ys,i) : S.Value}) ->
  {G.eval(actual,env,p) == U.result(check,xs,ys,i) : S.Value}:
  %fit : {G.eval(actual,env,_) == U.result(check,xs,ys,i) : S.Value}
  %syntax : {G.execute(_,env,U.policy(check)) == U.result(check,xs,ys,i) : S.Value}
  %args : {G.execute(body,_,U.policy(check)) == U.result(check,xs,ys,i) : S.Value}
  done

# The two sides of the source meet here as plain arguments. Neither tree
# is unfolded while they are joined.
def joins(+check: U.Mode,+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+actual: G.Expr,
          syntax: {G.Block{R.tree(S.rows(ys),check,xs,1n+S.rows(ys))} == G.prepare(actual,C.inputs(xs,ys,id)) : G.Expr},
          fit: {U.policy(check) == p : S.Policy}) ->
  {G.eval(actual,C.inputs(xs,ys,id),p) == U.result(check,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  project(check,p,actual,C.inputs(xs,ys,id),R.tree(S.rows(ys),check,xs,1n+S.rows(ys)),T.start(xs,ys,i,G.EmptyEnv{}),xs,ys,i,
    syntax,{==},fit,R.execute(check,xs,ys,i,G.EmptyEnv{}))

def source(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == U.result(U.Plain{p},xs,ys,S.bits64(id)) : S.Value}:
  joins(U.Plain{p},p,xs,ys,id,C.tree(),{==},{==})

def checked(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) == U.result(U.Checked{},xs,ys,S.bits64(id)) : S.Value}:
  joins(U.Checked{},S.Exact{},xs,ys,id,K.enforce(C.tree(),Q.rules()),{==},{==})

# A checked search that answers is the plain search, and one that meets
# the entry condition always answers.
def agreed(+xs: U.Rows(),+ys: U.Rows(),+a: X.Reply,+b: X.Reply,good: V.Good(xs,ys,a),le: P.Below(a,b)) -> {a == b : X.Reply}:
  match a:
    case X.Failed{}: Empty.absurd({X.Failed{} == b : X.Reply},good)
    case X.Flagged{x,zs}: Equal.sym(X.Reply,b,X.Flagged{x,zs},le)

def allowed(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {U.run(1n+S.rows(ys),U.Checked{},xs,ys,i) == U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i) : X.Reply}:
  agreed(xs,ys,U.run(1n+S.rows(ys),U.Checked{},xs,ys,i),U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i),F.total(xs,ys,i,ok),P.run(1n+S.rows(ys),xs)(ys,i))

# Under the entry condition the call checks leave the answer alone. The
# two syntax trees stay behind their own theorems.
def joined(-checks: S.Value,-plain: S.Value,-a: S.Value,-b: S.Value,left: {checks == a : S.Value},same: {a == b : S.Value},
           right: {plain == b : S.Value}) -> {checks == plain : S.Value}:
  %Equal.sym(S.Value,plain,b,right) : {checks == _ : S.Value}
  %same : {checks == _ : S.Value}
  left

def result(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {U.result(U.Checked{},xs,ys,i) == U.result(U.Plain{S.Exact{}},xs,ys,i) : S.Value}:
  Equal.cong(X.Reply,S.Value,r => X.value(xs,r),U.run(1n+S.rows(ys),U.Checked{},xs,ys,i),U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i),allowed(xs,ys,i,ok))

def calls(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {H.allowed(xs,ys,S.bits64(id)) == True{} : Bool}) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  joined(G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}),G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),
    U.result(U.Checked{},xs,ys,i),U.result(U.Plain{S.Exact{}},xs,ys,i),checked(xs,ys,id),result(xs,ys,i,ok),source(S.Exact{},xs,ys,id))
