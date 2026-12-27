import Base
import ./FlatScanArguments.bend as AA
import ./FlatScanArm.bend as O
import ./FlatScanArmMode.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanImage.bend as I
import ./FlatScanRule.bend as Z
import ./FrameCode.bend as B
import ./FrameRule.bend as F
import ./FrameRun.bend as U
import ./FrameSource.bend as T
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as K

# A zero region width reaches the final child. Its recursive visits
# use the same outer budget, although all queried rows are current.
def call(body: G.Expr) -> G.Expr:
  AA.call(12n,90n,91n,body)

def body(types: Nat,nodes: Nat,d: Nat) -> G.Expr:
  G.Block{G.Expanded{B.tree(K.Plain{S.Exact{}},types,nodes,d)}}

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {O.frame(P.code(xs,ys,id)) == call(body(S.rows(ys),S.rows(xs),1n+S.rows(ys))) : G.Expr}:
  {==}

# The selected child is unguarded. Prove this before expanding
# the first recursive layer or matching the schedule at the call.
def expanded(+types: Nat,+nodes: Nat,+d: Nat,+p: S.Policy) ->
  {G.Block{G.Expanded{B.tree(K.Plain{p},types,nodes,d)}} == body(types,nodes,d) : G.Expr}:
  {==}

def alias(+r: S.Value,+i: S.Value) ->
  {M.callee5(r,i) == M.query4(AA.plan(r),0n,r,i,S.Fault{}) : S.Value}:
  {==}

def table(+s: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.query4(s,0n,E.record(xs,ys),S.word(i),S.Fault{}) ==
    V.call(B.Model{},s,G.EmptyEnv{},xs,ys,S.word(i)) : S.Value}:
  {==}

def invoke_model(+r: S.Value,+i: S.Value,+s: S.Schedule,+ask: S.Value,+out: S.Value,
                 same: {AA.plan(r) == s : S.Schedule},
                 seen: {M.query4(s,0n,r,i,S.Fault{}) == ask : S.Value},
                 ran: {ask == out : S.Value}) ->
  {M.callee5(r,i) == out : S.Value}:
  %Equal.sym(S.Value,M.callee5(r,i),M.query4(AA.plan(r),0n,r,i,S.Fault{}),alias(r,i)) :
    {_ == out : S.Value}
  %Equal.sym(S.Schedule,AA.plan(r),s,same) : {M.query4(_,0n,r,i,S.Fault{}) == out : S.Value}
  %Equal.sym(S.Value,M.query4(s,0n,r,i,S.Fault{}),ask,seen) : {_ == out : S.Value}
  ran

def model(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.callee5(E.record(xs,ys),S.word(i)) == F.result(K.Plain{S.Exact{}},xs,ys,i) : S.Value}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +ask = V.call(B.Model{},s,G.EmptyEnv{},xs,ys,S.word(i))
  invoke_model(E.record(xs,ys),S.word(i),s,ask,F.result(K.Plain{S.Exact{}},xs,ys,i),
    {==},table(s,xs,ys,i),T.model(xs,ys,i))

def input(xs: K.Rows(),ys: K.Rows(),i: Nat,env: G.Env) -> G.Env:
  G.Bind{91n,S.word(i),G.Bind{90n,E.record(xs,ys),env}}

def source(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+p: S.Policy) ->
  {G.execute(body(S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,i,env),p) == F.result(K.Plain{p},xs,ys,i) : S.Value}:
  +m : K.Mode = K.Plain{p}
  +tree = B.tree(m,S.rows(ys),S.rows(xs),1n+S.rows(ys))
  +scope = U.input(env,xs,ys,i)
  +out = F.result(m,xs,ys,i)
  AA.ready(tree,scope,p,out,body(S.rows(ys),S.rows(xs),1n+S.rows(ys)),input(xs,ys,i,env),
    expanded(S.rows(ys),S.rows(xs),1n+S.rows(ys),p),{==},
    U.moded(m,p,tree,scope,out,{==},U.execute(m,env,xs,ys,i)))

def enter(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+i: Nat,+env: G.Env,+p: S.Policy,+body: G.Expr,
          +actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          read: {A.element(E.record(xs,ys),S.word(k)) == S.word(i) : S.Value}) ->
  {G.execute(call(body),env,p) == G.execute(body,input(xs,ys,i,env),p) : S.Value}:
  AA.args(xs,ys,k,i,env,p,body,12n,90n,91n,actual,actual,key,read)

def invoke(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+env: G.Env,+p: S.Policy,
           actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
           key: {G.lookup(env,34n) == S.word(k) : S.Value},
           inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}) ->
  {G.execute(call(body(S.rows(ys),S.rows(xs),1n+S.rows(ys))),env,p) == F.result(K.Plain{p},xs,ys,Z.element(ys,k)) : S.Value}:
  +x = body(S.rows(ys),S.rows(xs),1n+S.rows(ys))
  +i = Z.element(ys,k)
  Equal.trans(S.Value,G.execute(call(x),env,p),G.execute(x,input(xs,ys,i,env),p),F.result(K.Plain{p},xs,ys,i),
    enter(xs,ys,k,i,env,p,x,actual,key,I.record(xs,ys,k,inside)),source(xs,ys,i,env,p))

def resolve(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,+p: S.Policy,
            actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
            key: {G.lookup(env,34n) == S.word(k) : S.Value},
            inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
            len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {G.execute(O.frame(P.code(xs,ys,id)),env,p) == F.result(K.Plain{p},xs,zs,Z.element(zs,k)) : S.Value}:
  +out = F.result(K.Plain{p},xs,zs,Z.element(zs,k))
  +x = call(body(S.rows(ys),S.rows(xs),1n+S.rows(ys)))
  %Equal.sym(G.Expr,O.frame(P.code(xs,ys,id)),x,prepared(xs,ys,id)) : {G.execute(_,env,p) == out : S.Value}
  %len : {G.execute(call(body(_,S.rows(xs),1n+_)),env,p) == out : S.Value}
  invoke(xs,zs,k,env,p,actual,key,inside)

# Resolve the test selecting the fourth child before opening either
# its prepared expression or the model's schedule.
def select(+q: P.Run,+x: G.Expr,+env: G.Env,+r: S.Value,+k: Nat,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           read: {A.element(r,S.word(k)) == S.word(i) : S.Value},
           captured: {G.execute(x,env,P.policy(q)) == F.result(K.Plain{P.policy(q)},xs,ys,i) : S.Value},
           lowered: {M.callee5(r,S.word(i)) == F.result(K.Plain{S.Exact{}},xs,ys,i) : S.Value}) ->
  {O.fourth(P.source(q),x,P.policy(q),env,r,k) == F.result(K.Plain{P.policy(q)},xs,ys,i) : S.Value}:
  match q:
    case P.Source{m}: captured
    case P.Model{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee5(r,_) == F.result(K.Plain{S.Exact{}},xs,ys,i) : S.Value}
      lowered
    case P.PlainModel{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee5(r,_) == F.result(K.Plain{S.Exact{}},xs,ys,i) : S.Value}
      lowered

def query(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,
          actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {O.fourth(P.source(q),O.frame(P.code(xs,ys,id)),P.policy(q),env,E.record(xs,zs),k) ==
   F.result(K.Plain{P.policy(q)},xs,zs,Z.element(zs,k)) : S.Value}:
  +i = Z.element(zs,k)
  select(q,O.frame(P.code(xs,ys,id)),env,E.record(xs,zs),k,xs,zs,i,I.record(xs,zs,k,inside),
    resolve(xs,ys,zs,id,k,env,P.policy(q),actual,key,inside,len),
    model(xs,zs,i))
