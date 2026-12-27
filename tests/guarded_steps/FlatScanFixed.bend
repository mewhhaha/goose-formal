import Base
import ./BINDINGS.bend as N
import ./Capture.bend as C
import ./FlatScanArguments.bend as AA
import ./FlatScanArm.bend as O
import ./FlatScanArmMode.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanImage.bend as I
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionCacheSource.bend as Y
import ./Rename.bend as B
import ./RenameQuery.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageAgree.bend as T
import ./StorageCache.bend as H
import ./StorageFrame.bend as F
import ./StorageRule.bend as V
import ./StorageSource.bend as U
import ./TailRule.bend as K

# The fixed-storage query is selected only when the image test fails.
# Resolve the recursion at the outer rank, then run it in the new frame.
def call(body: G.Expr) -> G.Expr:
  AA.call(9n,52n,53n,body)

def body(depth: Nat,links: Nat) -> G.Expr:
  G.Block{G.Expanded{G.descend(depth,links,C.region9(C.fold9()))}}

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {O.fixed(P.code(xs,ys,id)) == call(body(1n+S.rows(ys),1n+S.rows(xs))) : G.Expr}:
  {==}

def alias(+r: S.Value,+i: S.Value) ->
  {M.callee3(r,i) == M.query13(AA.plan(r),r,i) : S.Value}:
  {==}

def table(+s: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.query13(s,E.record(xs,ys),S.word(i)) ==
    N.storage_model(s,Y.input(xs,ys),S.word(i)) : S.Value}:
  {==}

def invoke_model(+r: S.Value,+i: S.Value,+s: S.Schedule,+ask: S.Value,+out: S.Value,
                 same: {AA.plan(r) == s : S.Schedule},
                 seen: {M.query13(s,r,i) == ask : S.Value},
                 ran: {ask == out : S.Value}) ->
  {M.callee3(r,i) == out : S.Value}:
  %Equal.sym(S.Value,M.callee3(r,i),M.query13(AA.plan(r),r,i),alias(r,i)) :
    {_ == out : S.Value}
  %Equal.sym(S.Schedule,AA.plan(r),s,same) : {M.query13(_,r,i) == out : S.Value}
  %Equal.sym(S.Value,M.query13(s,r,i),ask,seen) : {_ == out : S.Value}
  ran

def model(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.callee3(E.record(xs,ys),S.word(i)) == V.result(S.Exact{},xs,ys,i) : S.Value}:
  +s = V.plan(xs,ys)
  +ask = N.storage_model(s,Y.input(xs,ys),S.word(i))
  invoke_model(E.record(xs,ys),S.word(i),s,ask,V.result(S.Exact{},xs,ys,i),
    {==},table(s,xs,ys,i),T.query_result(xs,ys,i))

# An explicit inverse on all slots of the query also preserves the
# variables used by the two memo helpers and the field loop.
def pulled(m: B.Names,+env: G.Env) -> G.Env:
  match m:
    case B.NoSlots{}: G.EmptyEnv{}
    case B.Slot{a,b,rest}: G.Bind{a,G.lookup(env,b),pulled(rest,env)}

def input(xs: K.Rows(),ys: K.Rows(),i: Nat,env: G.Env) -> G.Env:
  G.Bind{53n,S.word(i),G.Bind{52n,E.record(xs,ys),env}}

def rename() ->
  {C.region9(C.fold9()) == B.move(U.frame(False{}),N.storage_names()) : G.Expr}:
  {==}

def good() -> {B.good(U.frame(False{}),B.slots(N.storage_names())) == True{} : Bool}:
  {==}

def same(+r: S.Value,+i: S.Value,+env: G.Env) ->
  B.Same(B.slots(N.storage_names()),G.Bind{53n,i,G.Bind{52n,r,env}},
    F.input(r,i,pulled(B.slots(N.storage_names()),G.Bind{53n,i,G.Bind{52n,r,env}}))):
  {==}

# Match the imported storage proof at its own policy before unfolding
# the first query. Keep the recursive schedule abstract during renaming.
def policy(+check: Bool,+p: S.Policy,+x: G.Expr,+env: G.Env,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           same: {H.policy(check,p) == p : S.Policy},
           run: {G.execute(x,env,H.policy(check,p)) ==
                 X.value(xs,V.run(V.plan(xs,ys),H.policy(check,p),xs,ys,D.At{i})) : S.Value}) ->
  {G.execute(x,env,p) == V.result(p,xs,ys,i) : S.Value}:
  %same : {G.execute(x,env,_) == X.value(xs,V.run(V.plan(xs,ys),_,xs,ys,D.At{i})) : S.Value}
  run

def renamed(+n: Nat,+l: Nat,+new: G.Env,+old: G.Env,+p: S.Policy,+out: S.Value,
            rel: B.Same(B.slots(N.storage_names()),new,old),
            run: {G.execute(U.tree(False{},l,n),old,p) == out : S.Value}) ->
  {G.execute(body(n,l),new,p) == out : S.Value}:
  +before = U.frame(False{})
  +after = B.move(before,N.storage_names())
  %Equal.sym(G.Expr,C.region9(C.fold9()),after,rename()) : {G.execute(G.descend(n,l,_),new,p) == out : S.Value}
  Equal.trans(S.Value,G.execute(G.descend(n,l,after),new,p),G.execute(G.descend(n,l,before),old,p),out,
    Q.query(n,l,before,N.storage_names(),new,old,p,good(),rel),run)

def source(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+p: S.Policy) ->
  {G.execute(body(1n+S.rows(ys),1n+S.rows(xs)),input(xs,ys,i,env),p) == V.result(p,xs,ys,i) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +l : Nat = 1n+S.rows(xs)
  +new = input(xs,ys,i,env)
  +past = pulled(B.slots(N.storage_names()),new)
  +old = F.input(Y.input(xs,ys),S.word(i),past)
  renamed(n,l,new,old,p,V.result(p,xs,ys,i),same(E.record(xs,ys),S.word(i),env),
    policy(False{},p,U.tree(False{},l,n),old,xs,ys,i,{==},
      U.execute(False{},p,xs,ys,i,n,V.plan(xs,ys),{==},past,{==})))

def enter(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+i: Nat,+env: G.Env,+p: S.Policy,+body: G.Expr,
          +actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          read: {A.element(E.record(xs,ys),S.word(k)) == S.word(i) : S.Value}) ->
  {G.execute(call(body),env,p) == G.execute(body,input(xs,ys,i,env),p) : S.Value}:
  AA.args(xs,ys,k,i,env,p,body,9n,52n,53n,actual,actual,key,read)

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
  {G.execute(O.fixed(P.code(xs,ys,id)),env,p) == V.result(p,xs,zs,Z.element(zs,k)) : S.Value}:
  +out = V.result(p,xs,zs,Z.element(zs,k))
  +x = call(body(1n+S.rows(ys),1n+S.rows(xs)))
  %Equal.sym(G.Expr,O.fixed(P.code(xs,ys,id)),x,prepared(xs,ys,id)) : {G.execute(_,env,p) == out : S.Value}
  %len : {G.execute(call(body(1n+_,1n+S.rows(xs))),env,p) == out : S.Value}
  invoke(xs,zs,k,env,p,actual,key,inside)

# Resolve the test selecting the second child before opening either
# its prepared expression or the model's schedule.
def select(+q: P.Run,+x: G.Expr,+env: G.Env,+r: S.Value,+k: Nat,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           read: {A.element(r,S.word(k)) == S.word(i) : S.Value},
           captured: {G.execute(x,env,P.policy(q)) == V.result(P.policy(q),xs,ys,i) : S.Value},
           lowered: {M.callee3(r,S.word(i)) == V.result(S.Exact{},xs,ys,i) : S.Value}) ->
  {O.second(P.source(q),x,P.policy(q),env,r,k) == V.result(P.policy(q),xs,ys,i) : S.Value}:
  match q:
    case P.Source{m}: captured
    case P.Model{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee3(r,_) == V.result(S.Exact{},xs,ys,i) : S.Value}
      lowered
    case P.PlainModel{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee3(r,_) == V.result(S.Exact{},xs,ys,i) : S.Value}
      lowered

def query(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,
          actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {O.second(P.source(q),O.fixed(P.code(xs,ys,id)),P.policy(q),env,E.record(xs,zs),k) ==
   V.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}:
  +i = Z.element(zs,k)
  select(q,O.fixed(P.code(xs,ys,id)),env,E.record(xs,zs),k,xs,zs,i,I.record(xs,zs,k,inside),
    resolve(xs,ys,zs,id,k,env,P.policy(q),actual,key,inside,len),
    model(xs,zs,i))
