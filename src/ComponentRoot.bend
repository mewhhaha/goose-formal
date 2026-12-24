import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./FrameCases.bend as A
import ./FrameCode.bend as F
import ./FrameGraph.bend as E
import ./FrameRule.bend as R
import ./FrameRun.bend as N
import ./FrameSource.bend as Z
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./Model.bend as M
import ./RegionCache.bend as C
import ./Requires.bend as Q
import ./RunFrame.bend as Y
import ./Semantics.bend as S
import ./TailRule.bend as U

# cc_root_component_size as the checked function. It answers for an encoded
# integer itself and asks cc_frame_size for every other type.
def reply(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> C.Reply:
  R.component(ys,i,A.reply(c,xs,ys,i))

def result(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> S.Value:
  C.value(xs,reply(c,xs,ys,i))

# The helper of the pair, once its query has answered.
def parted(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+v: S.Value,+r: C.Reply,ran: {v == C.value(xs,r) : S.Value}) ->
  {V.part(V.receiver(xs,ys),S.word(i),v) == C.value(xs,R.component(ys,i,r)) : S.Value}:
  %Equal.sym(S.Value,v,C.value(xs,r),ran) : {V.part(V.receiver(xs,ys),S.word(i),_) == C.value(xs,R.component(ys,i,r)) : S.Value}
  V.component(xs,ys,i,r)

def modelled(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == V.part(V.receiver(xs,ys),S.word(S.bits64(id)),V.call(F.Model{},A.plan(xs,ys),G.EmptyEnv{},xs,ys,S.word(S.bits64(id)))) : S.Value}:
  {==}

def model(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +v = V.call(F.Model{},A.plan(xs,ys),G.EmptyEnv{},xs,ys,S.word(i))
  Equal.trans(S.Value,M.run(xs,ys,id),V.part(V.receiver(xs,ys),S.word(i),v),result(U.Plain{S.Exact{}},xs,ys,i),modelled(xs,ys,id),
    parted(xs,ys,i,v,A.reply(U.Plain{S.Exact{}},xs,ys,i),Z.model(xs,ys,i)))

# The captured body around its one query.
def around(query: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Integer{0n}},
      G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{0n}}}, G.Constant{0n, 3n}}},
      G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{10n}}}, G.Integer{1n}}},
    G.Block{G.Return{G.Pair{G.Integer{10n}, G.Name{0n}}}},
    G.Return{G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Name{1n}, query}}}}}}

def input(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> G.Env:
  G.Bind{1n,S.word(i),G.Bind{0n,V.receiver(xs,ys),G.EmptyEnv{}}}

def asked(+p: S.Policy,+query: G.Expr,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(around(query),input(xs,ys,i),p) ==
   V.part(V.receiver(xs,ys),S.word(i),G.execute(query,N.input(input(xs,ys,i),xs,ys,i),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

# Compare the prepared syntax and the argument frame before evaluation.
def project(+p: S.Policy,+actual: G.Expr,+env: G.Env,+query: G.Expr,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: C.Reply,
            syntax: {around(query) == G.prepare(actual,env) : G.Expr},args: {input(xs,ys,i) == env : G.Env},
            ran: {G.execute(query,N.input(input(xs,ys,i),xs,ys,i),p) == C.value(xs,r) : S.Value}) ->
  {G.eval(actual,env,p) == C.value(xs,R.component(ys,i,r)) : S.Value}:
  +goal = C.value(xs,R.component(ys,i,r))
  +v = G.execute(query,N.input(input(xs,ys,i),xs,ys,i),p)
  %syntax : {G.execute(_,env,p) == goal : S.Value}
  %args : {G.execute(around(query),_,p) == goal : S.Value}
  Equal.trans(S.Value,G.execute(around(query),input(xs,ys,i),p),V.part(V.receiver(xs,ys),S.word(i),v),goal,asked(p,query,xs,ys,i),parted(xs,ys,i,v,r,ran))

def tree(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows()) -> G.Expr:
  F.tree(c,S.rows(ys),S.rows(xs),1n+S.rows(ys))

def named(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> {R.result(c,xs,ys,i) == C.value(xs,A.reply(c,xs,ys,i)) : S.Value}:
  {==}

# The mode stays a variable here, so that nothing unfolds the run.
def ran(+c: U.Mode,+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,same: {U.policy(c) == p : S.Policy}) ->
  {G.execute(tree(c,xs,ys),N.input(input(xs,ys,i),xs,ys,i),p) == C.value(xs,A.reply(c,xs,ys,i)) : S.Value}:
  +env = N.input(input(xs,ys,i),xs,ys,i)
  %named(c,xs,ys,i) : {G.execute(tree(c,xs,ys),env,p) == _ : S.Value}
  N.moded(c,p,tree(c,xs,ys),env,R.result(c,xs,ys,i),same,N.execute(c,input(xs,ys,i),xs,ys,i))

def blocked(+p: S.Policy,+body: G.Expr,+env: G.Env,+goal: S.Value,ran: {G.execute(body,env,p) == goal : S.Value}) ->
  {G.execute(G.Block{body},env,p) == goal : S.Value}:
  ran

def framed(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) -> {input(xs,ys,S.bits64(id)) == T.inputs(xs,ys,id) : G.Env}:
  {==}

def written(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {around(G.Block{tree(U.Plain{p},xs,ys)}) == G.prepare(T.tree(),T.inputs(xs,ys,id)) : G.Expr}:
  {==}

# The captured tree and its frame are variables as well.
def joined(+c: U.Mode,+p: S.Policy,+actual: G.Expr,+env: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+query: G.Expr,
           syntax: {around(query) == G.prepare(actual,env) : G.Expr},args: {input(xs,ys,i) == env : G.Env},
           ran: {G.execute(query,N.input(input(xs,ys,i),xs,ys,i),p) == C.value(xs,A.reply(c,xs,ys,i)) : S.Value}) ->
  {G.eval(actual,env,p) == result(c,xs,ys,i) : S.Value}:
  project(p,actual,env,query,xs,ys,i,A.reply(c,xs,ys,i),syntax,args,ran)

def closed(+c: U.Mode,+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,same: {U.policy(c) == p : S.Policy}) ->
  {G.execute(G.Block{tree(c,xs,ys)},N.input(input(xs,ys,i),xs,ys,i),p) == C.value(xs,A.reply(c,xs,ys,i)) : S.Value}:
  blocked(p,tree(c,xs,ys),N.input(input(xs,ys,i),xs,ys,i),C.value(xs,A.reply(c,xs,ys,i)),ran(c,p,xs,ys,i,same))

def source(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == result(U.Plain{p},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +c : U.Mode = U.Plain{p}
  joined(c,p,T.tree(),T.inputs(xs,ys,id),xs,ys,i,G.Block{tree(c,xs,ys)},written(p,xs,ys,id),framed(xs,ys,id),closed(c,p,xs,ys,i,{==}))

# The condition of the query guards the call from outside, but no call
# inside the recursion.
def rule() -> G.Expr:
  Y.precondition(Q.rules(),1n)

def guarded(+body: G.Expr,+env: G.Env,+goal: S.Value,test: {G.execute(rule(),env,S.Exact{}) == S.bit(True{}) : S.Value},
            ran: {G.execute(body,env,S.Exact{}) == goal : S.Value}) ->
  {G.execute(G.If{rule(),G.Block{body},G.Abort{}},env,S.Exact{}) == goal : S.Value}:
  %Equal.sym(S.Value,G.execute(rule(),env,S.Exact{}),S.bit(True{}),test) :
    {S.choose(_,G.execute(body,env,S.Exact{}),S.Fault{}) == goal : S.Value}
  ran

def ruled(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(rule(),N.input(input(xs,ys,i),xs,ys,i),S.Exact{}) == S.bit(E.allowed(xs,ys,i)) : S.Value}:
  {==}

def tested(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(rule(),N.input(input(xs,ys,i),xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}:
  %ok : {G.execute(rule(),N.input(input(xs,ys,i),xs,ys,i),S.Exact{}) == S.bit(_) : S.Value}
  ruled(xs,ys,i)

def enforced(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) ->
  {around(G.If{rule(),G.Block{tree(U.Checked{},xs,ys)},G.Abort{}}) == G.prepare(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id)) : G.Expr}:
  {==}

def strict(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool},same: {U.policy(c) == S.Exact{} : S.Policy}) ->
  {G.execute(G.If{rule(),G.Block{tree(c,xs,ys)},G.Abort{}},N.input(input(xs,ys,i),xs,ys,i),S.Exact{}) == C.value(xs,A.reply(c,xs,ys,i)) : S.Value}:
  guarded(tree(c,xs,ys),N.input(input(xs,ys,i),xs,ys,i),C.value(xs,A.reply(c,xs,ys,i)),tested(xs,ys,i,ok),ran(c,S.Exact{},xs,ys,i,same))

def checked(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) == result(U.Checked{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +c : U.Mode = U.Checked{}
  joined(c,S.Exact{},K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),xs,ys,i,G.If{rule(),G.Block{tree(c,xs,ys)},G.Abort{}},
    enforced(xs,ys,id),framed(xs,ys,id),strict(c,xs,ys,i,ok,{==}))
