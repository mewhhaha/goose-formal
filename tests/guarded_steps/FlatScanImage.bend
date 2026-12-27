import Base
import ./BINDINGS.bend as N
import ./FlatScanArguments.bend as AA
import ./FlatScanArm.bend as O
import ./FlatScanArmMode.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeFrame.bend as H
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionImageSource.bend as U
import ./RegionModel.bend as L
import ./RegionVisit.bend as V
import ./Semantics.bend as S
import ./TailRule.bend as K

# The first reference query receives the element of the type selected
# by this field. The ranked caller resolved its children on the original
# table sizes before any field was visited.
def call(body: G.Expr) -> G.Expr:
  AA.call(6n,35n,36n,body)

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {O.image(P.code(xs,ys,id)) == call(U.classify(1n+S.rows(ys),1n+S.rows(xs))) : G.Expr}:
  {==}

def align(+r: S.Value,+s: S.Value,+i: S.Value,+out: S.Value,
          same: {r == s : S.Value},
          lowered: {N.image_model(s,i) == out : S.Value}) ->
  {M.callee2(r,i) == out : S.Value}:
  %Equal.sym(S.Value,r,s,same) : {M.callee2(_,i) == out : S.Value}
  lowered

def model(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  {M.callee2(E.record(xs,ys),S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  align(E.record(xs,ys),V.receiver(xs,ys),S.word(i),X.result(S.Exact{},xs,ys,i),{==},L.image(xs,ys,i))

def record(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,
           inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}) ->
  {A.element(E.record(xs,ys),S.word(k)) == S.word(Z.element(ys,k)) : S.Value}:
  +i = Z.element(ys,k)
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},inside) : {S.within(_,S.word(i)) == S.word(i) : S.Value}
  {==}

def enter(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+i: Nat,+env: G.Env,+p: S.Policy,+body: G.Expr,
          +actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          read: {A.element(E.record(xs,ys),S.word(k)) == S.word(i) : S.Value}) ->
  {G.execute(call(body),env,p) == G.execute(body,H.input(xs,ys,i,env),p) : S.Value}:
  AA.args(xs,ys,k,i,env,p,body,6n,35n,36n,actual,actual,key,read)

def invoke(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+env: G.Env,+p: S.Policy,
           actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
           key: {G.lookup(env,34n) == S.word(k) : S.Value},
           inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}) ->
  {G.execute(call(U.classify(1n+S.rows(ys),1n+S.rows(xs))),env,p) == X.result(p,xs,ys,Z.element(ys,k)) : S.Value}:
  +body = U.classify(1n+S.rows(ys),1n+S.rows(xs))
  +i = Z.element(ys,k)
  Equal.trans(S.Value,G.execute(call(body),env,p),G.execute(body,H.input(xs,ys,i,env),p),X.result(p,xs,ys,i),
    enter(xs,ys,k,i,env,p,body,actual,key,record(xs,ys,k,inside)),U.source(p,xs,ys,i,env))

def resolve(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,+p: S.Policy,
            actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
            key: {G.lookup(env,34n) == S.word(k) : S.Value},
            inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
            len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {G.execute(O.image(P.code(xs,ys,id)),env,p) == X.result(p,xs,zs,Z.element(zs,k)) : S.Value}:
  +out = X.result(p,xs,zs,Z.element(zs,k))
  +x = call(U.classify(1n+S.rows(ys),1n+S.rows(xs)))
  %Equal.sym(G.Expr,O.image(P.code(xs,ys,id)),x,prepared(xs,ys,id)) : {G.execute(_,env,p) == out : S.Value}
  %len : {G.execute(call(U.classify(1n+_,1n+S.rows(xs))),env,p) == out : S.Value}
  invoke(xs,zs,k,env,p,actual,key,inside)

# Resolve the test selecting the first child before opening either
# its prepared expression or the model's schedule.
def select(+q: P.Run,+x: G.Expr,+env: G.Env,+r: S.Value,+k: Nat,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           read: {A.element(r,S.word(k)) == S.word(i) : S.Value},
           captured: {G.execute(x,env,P.policy(q)) == X.result(P.policy(q),xs,ys,i) : S.Value},
           lowered: {M.callee2(r,S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}) ->
  {O.first(P.source(q),x,P.policy(q),env,r,k) == X.result(P.policy(q),xs,ys,i) : S.Value}:
  match q:
    case P.Source{m}: captured
    case P.Model{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee2(r,_) == X.result(S.Exact{},xs,ys,i) : S.Value}
      lowered
    case P.PlainModel{}:
      %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
        {M.callee2(r,_) == X.result(S.Exact{},xs,ys,i) : S.Value}
      lowered

def query(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+k: Nat,+env: G.Env,
          actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat}) ->
  {O.first(P.source(q),O.image(P.code(xs,ys,id)),P.policy(q),env,E.record(xs,zs),k) ==
   X.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}:
  +i = Z.element(zs,k)
  select(q,O.image(P.code(xs,ys,id)),env,E.record(xs,zs),k,xs,zs,i,record(xs,zs,k,inside),
    resolve(xs,ys,zs,id,k,env,P.policy(q),actual,key,inside,len),
    model(xs,zs,i))
