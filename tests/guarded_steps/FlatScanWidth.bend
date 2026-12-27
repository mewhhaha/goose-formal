import Base
import ./FlatScanArguments.bend as AA
import ./FlatScanArm.bend as O
import ./FlatScanArmMode.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanImage.bend as I
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./RegionCalls.bend as B
import ./RegionModel.bend as T
import ./RegionRule.bend as V
import ./RegionSource.bend as U
import ./RegionVisit.bend as J
import ./RegionVisitSource.bend as R
import ./Semantics.bend as S
import ./TailRule.bend as K

# A successful fixed-storage query hands the new receiver to the
# region-width query. The element is loaded again on those rows.
def call(body: G.Expr) -> G.Expr:
  AA.call(11n,71n,72n,body)

def body(+depth: Nat,links: Nat) -> G.Expr:
  G.Block{G.Expanded{U.tree(False{},depth,links,depth)}}

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {O.width(P.code(xs,ys,id)) == call(body(1n+S.rows(ys),1n+S.rows(xs))) : G.Expr}:
  {==}

def alias(+r: S.Value,+i: S.Value) ->
  {M.callee4(r,i) == M.query5(AA.plan(r),0n,r,i,S.Fault{}) : S.Value}:
  {==}

def table(+s: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.query5(s,0n,E.record(xs,ys),S.word(i),S.Fault{}) ==
    J.call(s,xs,ys,S.word(i)) : S.Value}:
  {==}

def invoke_model(+r: S.Value,+i: S.Value,+s: S.Schedule,+ask: S.Value,+out: S.Value,
                 same: {AA.plan(r) == s : S.Schedule},
                 seen: {M.query5(s,0n,r,i,S.Fault{}) == ask : S.Value},
                 ran: {ask == out : S.Value}) ->
  {M.callee4(r,i) == out : S.Value}:
  %Equal.sym(S.Value,M.callee4(r,i),M.query5(AA.plan(r),0n,r,i,S.Fault{}),alias(r,i)) :
    {_ == out : S.Value}
  %Equal.sym(S.Schedule,AA.plan(r),s,same) : {M.query5(_,0n,r,i,S.Fault{}) == out : S.Value}
  %Equal.sym(S.Value,M.query5(s,0n,r,i,S.Fault{}),ask,seen) : {_ == out : S.Value}
  ran

def model(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.callee4(E.record(xs,ys),S.word(i)) == V.result(S.Exact{},xs,ys,i) : S.Value}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +ask = J.call(s,xs,ys,S.word(i))
  invoke_model(E.record(xs,ys),S.word(i),s,ask,V.result(S.Exact{},xs,ys,i),
    {==},table(s,xs,ys,i),T.query(xs,ys,i))

def input(xs: K.Rows(),ys: K.Rows(),i: Nat,env: G.Env) -> G.Env:
  G.Bind{72n,S.word(i),G.Bind{71n,E.record(xs,ys),env}}

def policy(+check: Bool,+p: S.Policy,+x: G.Expr,+env: G.Env,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           same: {B.policy(check,p) == p : S.Policy},
           run: {G.execute(x,env,B.policy(check,p)) == V.result(B.policy(check,p),xs,ys,i) : S.Value}) ->
  {G.execute(x,env,p) == V.result(p,xs,ys,i) : S.Value}:
  %same : {G.execute(x,env,_) == V.result(_,xs,ys,i) : S.Value}
  run

def source(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+p: S.Policy) ->
  {G.execute(body(1n+S.rows(ys),1n+S.rows(xs)),input(xs,ys,i,env),p) == V.result(p,xs,ys,i) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +l : Nat = 1n+S.rows(xs)
  +tree = U.tree(False{},d,l,d)
  +scope = R.input(J.receiver(xs,ys),S.word(i),env)
  AA.ready(tree,scope,p,V.result(p,xs,ys,i),body(d,l),input(xs,ys,i,env),{==},{==},
    policy(False{},p,tree,scope,xs,ys,i,{==},U.execute(False{},p,xs,ys,i,env,{==})))

def enter(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+i: Nat,+env: G.Env,+p: S.Policy,+body: G.Expr,
          +actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          read: {A.element(E.record(xs,ys),S.word(k)) == S.word(i) : S.Value}) ->
  {G.execute(call(body),env,p) == G.execute(body,input(xs,ys,i,env),p) : S.Value}:
  AA.args(xs,ys,k,i,env,p,body,11n,71n,72n,actual,actual,key,read)

def invoke(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+env: G.Env,+p: S.Policy,
           actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
           key: {G.lookup(env,34n) == S.word(k) : S.Value},
           inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}) ->
  {G.execute(call(body(1n+S.rows(ys),1n+S.rows(xs))),env,p) == V.result(p,xs,ys,Z.element(ys,k)) : S.Value}:
  +x = body(1n+S.rows(ys),1n+S.rows(xs))
  +i = Z.element(ys,k)
  Equal.trans(S.Value,G.execute(call(x),env,p),G.execute(x,input(xs,ys,i,env),p),V.result(p,xs,ys,i),
    enter(xs,ys,k,i,env,p,x,actual,key,I.record(xs,ys,k,inside)),source(xs,ys,i,env,p))

def resolve(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,+p: S.Policy,
            actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
            key: {G.lookup(env,34n) == S.word(k) : S.Value},
            inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
            len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {G.execute(O.width(P.code(xs,ys,id)),env,p) == V.result(p,xs,zs,Z.element(zs,k)) : S.Value}:
  +out = V.result(p,xs,zs,Z.element(zs,k))
  +x = call(body(1n+S.rows(ys),1n+S.rows(xs)))
  %Equal.sym(G.Expr,O.width(P.code(xs,ys,id)),x,prepared(xs,ys,id)) : {G.execute(_,env,p) == out : S.Value}
  %len : {G.execute(call(body(1n+_,1n+S.rows(xs))),env,p) == out : S.Value}
  invoke(xs,zs,k,env,p,actual,key,inside)

# Resolve the test selecting the third child before opening either
# its prepared expression or the model's schedule.
def select(+q: P.Run,+x: G.Expr,+env: G.Env,+r: S.Value,+k: Nat,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           read: {A.element(r,S.word(k)) == S.word(i) : S.Value},
           captured: {G.execute(x,env,P.policy(q)) == V.result(P.policy(q),xs,ys,i) : S.Value},
           lowered: {M.callee4(r,S.word(i)) == V.result(S.Exact{},xs,ys,i) : S.Value}) ->
  {O.third(P.source(q),x,P.policy(q),env,r,k) == V.result(P.policy(q),xs,ys,i) : S.Value}:
  match q:
    case P.Source{m}: captured
    case P.Model{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee4(r,_) == V.result(S.Exact{},xs,ys,i) : S.Value}
      lowered
    case P.PlainModel{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee4(r,_) == V.result(S.Exact{},xs,ys,i) : S.Value}
      lowered

def query(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,
          actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {O.third(P.source(q),O.width(P.code(xs,ys,id)),P.policy(q),env,E.record(xs,zs),k) ==
   V.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}:
  +i = Z.element(zs,k)
  select(q,O.width(P.code(xs,ys,id)),env,E.record(xs,zs),k,xs,zs,i,I.record(xs,zs,k,inside),
    resolve(xs,ys,zs,id,k,env,P.policy(q),actual,key,inside,len),
    model(xs,zs,i))
