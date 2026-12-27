import Base
import ./FlatScanArm.bend as A
import ./FlatScanArmBridge.bend as B
import ./FlatScanArmMode.bend as P
import ./FlatScanArmPlain.bend as U
import ./FlatScanArmSelected.bend as R
import ./FlatScanArmTrace.bend as T
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./FrameRule.bend as H
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionRule.bend as V
import ./Semantics.bend as S
import ./StorageRule.bend as Y
import ./TailRule.bend as K

def ImageCall(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),x: G.Expr) -> Type:
  @+zs: K.Rows() -> @+k: Nat -> @+env: G.Env ->
  @actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value} ->
  @key: {G.lookup(env,34n) == S.word(k) : S.Value} ->
  @+inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} ->
  @len: {S.rows(zs) == S.rows(ys) : Nat} ->
   {A.first(P.source(q),A.image(x),P.policy(q),env,E.record(xs,zs),k) ==
    X.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}

def FixedCall(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),x: G.Expr) -> Type:
  @+zs: K.Rows() -> @+k: Nat -> @+env: G.Env ->
  @actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value} ->
  @key: {G.lookup(env,34n) == S.word(k) : S.Value} ->
  @+inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} ->
  @len: {S.rows(zs) == S.rows(ys) : Nat} ->
   {A.second(P.source(q),A.fixed(x),P.policy(q),env,E.record(xs,zs),k) ==
    Y.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}

def WidthCall(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),x: G.Expr) -> Type:
  @+zs: K.Rows() -> @+k: Nat -> @+env: G.Env ->
  @actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value} ->
  @key: {G.lookup(env,34n) == S.word(k) : S.Value} ->
  @+inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} ->
  @len: {S.rows(zs) == S.rows(ys) : Nat} ->
   {A.third(P.source(q),A.width(x),P.policy(q),env,E.record(xs,zs),k) ==
    V.result(P.policy(q),xs,zs,Z.element(zs,k)) : S.Value}

def FrameCall(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),x: G.Expr) -> Type:
  @+zs: K.Rows() -> @+k: Nat -> @+env: G.Env ->
  @actual: {G.lookup(env,0n) == E.record(xs,zs) : S.Value} ->
  @key: {G.lookup(env,34n) == S.word(k) : S.Value} ->
  @+inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} ->
  @len: {S.rows(zs) == S.rows(ys) : Nat} ->
   {A.fourth(P.source(q),A.frame(x),P.policy(q),env,E.record(xs,zs),k) ==
    H.result(K.Plain{P.policy(q)},xs,zs,Z.element(zs,k)) : S.Value}

# Compare the queries on a symbolic arm before selecting its actual slots.
# The same entry count resolves all four sites, while the key and
# receiver are taken from the table that actually reaches each call.
def imaged(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,
           ask: ImageCall(q,xs,ys,x),+env: G.Env,+b: Bool,+ts: K.Rows(),
           owner: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
           key: {G.lookup(env,34n) == S.word(k) : S.Value},
           inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
           len: {S.rows(zs) == S.rows(ys) : Nat},
           reply: T.ImageReply(P.mode(q),xs,zs,k,b,ts)) ->
  {A.first(P.source(q),A.image(x),P.policy(q),env,E.record(xs,zs),k) == R.flag(xs,ts,b) : S.Value}:
  +v = A.first(P.source(q),A.image(x),P.policy(q),env,E.record(xs,zs),k)
  +r = X.result(P.policy(q),xs,zs,Z.element(zs,k))
  Equal.trans(S.Value,v,r,R.flag(xs,ts,b),ask(zs,k,env,owner,key,inside,len),
    U.imaged(P.mode(q),xs,zs,k,b,ts,reply))

def fixed(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,
          ask: FixedCall(q,xs,ys,x),+env: G.Env,+b: Bool,+ts: K.Rows(),
          owner: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat},
          reply: T.FixedReply(P.mode(q),xs,zs,k,b,ts)) ->
  {A.second(P.source(q),A.fixed(x),P.policy(q),env,E.record(xs,zs),k) == R.flag(xs,ts,b) : S.Value}:
  +v = A.second(P.source(q),A.fixed(x),P.policy(q),env,E.record(xs,zs),k)
  +r = Y.result(P.policy(q),xs,zs,Z.element(zs,k))
  Equal.trans(S.Value,v,r,R.flag(xs,ts,b),ask(zs,k,env,owner,key,inside,len),
    U.fixed(P.mode(q),xs,zs,k,b,ts,reply))

def width(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,
          ask: WidthCall(q,xs,ys,x),+env: G.Env,+b: Nat,+ts: K.Rows(),
          owner: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat},
          reply: T.WidthReply(P.mode(q),xs,zs,k,b,ts)) ->
  {A.third(P.source(q),A.width(x),P.policy(q),env,E.record(xs,zs),k) == C.value(xs,C.Width{b,ts}) : S.Value}:
  +v = A.third(P.source(q),A.width(x),P.policy(q),env,E.record(xs,zs),k)
  +r = V.result(P.policy(q),xs,zs,Z.element(zs,k))
  Equal.trans(S.Value,v,r,C.value(xs,C.Width{b,ts}),ask(zs,k,env,owner,key,inside,len),
    U.width(P.mode(q),xs,zs,k,b,ts,reply))

def frame(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,
          ask: FrameCall(q,xs,ys,x),+env: G.Env,+b: Nat,+ts: K.Rows(),
          owner: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
          key: {G.lookup(env,34n) == S.word(k) : S.Value},
          inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
          len: {S.rows(zs) == S.rows(ys) : Nat},
          reply: T.FrameReply(P.mode(q),xs,zs,k,b,ts)) ->
  {A.fourth(P.source(q),A.frame(x),P.policy(q),env,E.record(xs,zs),k) == C.value(xs,C.Width{b,ts}) : S.Value}:
  +v = A.fourth(P.source(q),A.frame(x),P.policy(q),env,E.record(xs,zs),k)
  +r = H.result(K.Plain{P.policy(q)},xs,zs,Z.element(zs,k))
  Equal.trans(S.Value,v,r,C.value(xs,C.Width{b,ts}),ask(zs,k,env,owner,key,inside,len),
    U.frame(P.mode(q),xs,zs,k,b,ts,reply))

def present(+ys: K.Rows(),+zs: K.Rows(),+k: Nat,
            yes: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},same: T.Same(ys,zs)) ->
  {Nat.is_lt(k,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),same) : {Nat.is_lt(k,_) == True{} : Bool}
  yes

def length(+ys: K.Rows(),+zs: K.Rows(),+ts: K.Rows(),
           size: {S.rows(zs) == S.rows(ys) : Nat},same: T.Same(zs,ts)) ->
  {S.rows(ts) == S.rows(ys) : Nat}:
  Equal.trans(Nat,S.rows(ts),S.rows(zs),S.rows(ys),same,size)

def Child(+q: P.Run,+xs: K.Rows(),zs: K.Rows(),x: G.Expr,k: Nat,r: Z.Calls) -> Type:
  B.Supplied(P.source(q),x,P.policy(q),xs,zs,k,r)
