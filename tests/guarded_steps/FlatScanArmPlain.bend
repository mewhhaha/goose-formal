import Base
import ./FlatScanArmTrace.bend as T
import ./FlatScanRule.bend as Z
import ./FrameGraph.bend as G
import ./FramePlain.bend as P
import ./FrameRule.bend as F
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionGraph.bend as A
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./StorageRule.bend as V
import ./TailPlain.bend as U
import ./TailRule.bend as K

# A checked child can reject a call. Once it returns, every guard
# on that path passed and the unguarded computation has the same
# answer and receiver. In wrapping mode the rule is already plain.
def allowed(+m: K.Mode,+ok: Bool,+r: X.Reply,+b: Bool,+zs: K.Rows(),
            reply: {K.allow(m,ok,r) == X.Flagged{b,zs} : X.Reply}) ->
  {r == X.Flagged{b,zs} : X.Reply}:
  match m:
    case K.Plain{p}: reply
    case K.Checked{}:
      %reply : U.Below(_,r)
      U.allow(ok,r)

def imaged(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+b: Bool,+zs: K.Rows(),
           reply: T.ImageReply(m,xs,ys,k,b,zs)) ->
  {X.result(K.policy(m),xs,ys,Z.element(ys,k)) == X.value(xs,X.Flagged{b,zs}) : S.Value}:
  +i = Z.element(ys,k)
  +r = X.run(K.policy(m),xs,ys,i)
  Equal.cong(X.Reply,S.Value,v => X.value(xs,v),r,X.Flagged{b,zs},
    allowed(m,A.call(xs,ys,i),r,b,zs,reply))

def fixed(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+b: Bool,+zs: K.Rows(),
          reply: T.FixedReply(m,xs,ys,k,b,zs)) ->
  {V.result(K.policy(m),xs,ys,Z.element(ys,k)) == X.value(xs,X.Flagged{b,zs}) : S.Value}:
  +i = Z.element(ys,k)
  +r = V.run(V.plan(xs,ys),K.policy(m),xs,ys,D.At{i})
  Equal.cong(X.Reply,S.Value,v => X.value(xs,v),r,X.Flagged{b,zs},
    allowed(m,H.allowed(xs,ys,i),r,b,zs,reply))

def permitted(+m: K.Mode,+ok: Bool,+r: C.Reply,+w: Nat,+zs: K.Rows(),
              reply: {F.allow(m,ok,r) == C.Width{w,zs} : C.Reply}) ->
  {r == C.Width{w,zs} : C.Reply}:
  match m:
    case K.Plain{p}: reply
    case K.Checked{}:
      %reply : P.Below(_,r)
      P.allow(ok,r,r,P.self(r))

def width(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+w: Nat,+zs: K.Rows(),
          reply: T.WidthReply(m,xs,ys,k,w,zs)) ->
  {R.result(K.policy(m),xs,ys,Z.element(ys,k)) == C.value(xs,C.Width{w,zs}) : S.Value}:
  +i = Z.element(ys,k)
  +schedule = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +r = R.run(schedule,K.policy(m),1n,xs,ys,D.At{i},0n)
  Equal.cong(C.Reply,S.Value,v => C.value(xs,v),r,C.Width{w,zs},
    permitted(m,A.allowed(xs,ys,i),r,w,zs,reply))

def same(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+s: S.Schedule,+w: Nat,+zs: K.Rows(),
         reply: {F.run(s,m,F.Owner{},xs,ys,D.At{i},0n) == C.Width{w,zs} : C.Reply}) ->
  {F.run(s,K.Plain{K.policy(m)},F.Owner{},xs,ys,D.At{i},0n) == C.Width{w,zs} : C.Reply}:
  match m:
    case K.Plain{p}: reply
    case K.Checked{}:
      +r = F.run(s,K.Plain{S.Exact{}},F.Owner{},xs,ys,D.At{i},0n)
      %reply : P.Below(_,r)
      P.run(s,xs)(F.Owner{},ys,D.At{i},0n)

def frame(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+w: Nat,+zs: K.Rows(),
          reply: T.FrameReply(m,xs,ys,k,w,zs)) ->
  {F.result(K.Plain{K.policy(m)},xs,ys,Z.element(ys,k)) == C.value(xs,C.Width{w,zs}) : S.Value}:
  +i = Z.element(ys,k)
  +schedule = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +r = F.run(schedule,m,F.Owner{},xs,ys,D.At{i},0n)
  +out = F.run(schedule,K.Plain{K.policy(m)},F.Owner{},xs,ys,D.At{i},0n)
  Equal.cong(C.Reply,S.Value,v => C.value(xs,v),out,C.Width{w,zs},
    same(m,xs,ys,i,schedule,w,zs,permitted(m,G.allowed(xs,ys,i),r,w,zs,reply)))
