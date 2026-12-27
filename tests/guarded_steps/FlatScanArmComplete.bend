import Base
import ./FlatScanArm.bend as H
import ./FlatScanArmAdmission.bend as J
import ./FlatScanArmBridge.bend as B
import ./FlatScanArmReplies.bend as C
import ./FlatScanArmMode.bend as P
import ./FlatScanArmTrace.bend as T
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as K

# Keep the expression symbolic while choosing the reply. Each
# field uses the proofs instantiated at the latest receiver.
def give(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+x: G.Expr,
         +zs: K.Rows(),+k: Nat,same: {P.code(xs,ys,id) == x : G.Expr},
         size: {S.rows(zs) == S.rows(ys) : Nat}) ->
  J.Provide(P.source(q),P.mode(q),x,P.policy(q),xs,zs,k):
  +m = P.mode(q)
  ok => C.through(q,xs,ys,zs,x,k,Z.calls(m,xs,zs,k),C.prepared(q,xs,ys,id,x,same),size,ok,T.calls(m,xs,zs,k))

def ready(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+x: G.Expr,
          +same: {P.code(xs,ys,id) == x : G.Expr},n: Nat) ->
  J.Rest(P.source(q),n,P.mode(q),x,P.policy(q),xs,S.rows(ys)):
  match n:
    case 0n: +zs => +j => +b => +size => +done => Unit{}
    case 1n++k: +zs => +j => +b => +size => +done =>
      J.step(P.source(q),k,P.mode(q),x,P.policy(q),xs,S.rows(ys),zs,j,b,size,done,
        give(q,xs,ys,id,x,zs,B.index(xs,j),same,size),ready(q,xs,ys,id,x,same,k))

# Retain the checked field shape and the selected reader together
# until the walk's fuel and initial context have been chosen.
def Visits(+s: Bool,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+len: Nat) -> Type:
  @+k: Nat -> J.Rest(s,k,m,x,p,xs,len)

def Request(+s: Bool,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+len: Nat) -> Type:
  B.Shape(x) & Visits(s,m,x,p,xs,len)

def assigned(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+x: G.Expr,
             +same: {P.code(xs,ys,id) == x : G.Expr},shape: B.Shape(x)) ->
  Request(P.source(q),P.mode(q),x,P.policy(q),xs,S.rows(ys)):
  (shape,+k => ready(q,xs,ys,id,x,same,k))

# Choose the reader before specializing its program. This keeps the
# policy and proof of admission aligned under every visit count.
def selected(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+s: Bool,+m: K.Mode,+p: S.Policy,
             source: {P.source(q) == s : Bool},mode: {P.mode(q) == m : K.Mode},
             policy: {P.policy(q) == p : S.Policy}) ->
  Request(s,m,P.code(xs,ys,id),p,xs,S.rows(ys)):
  %policy : Request(s,m,P.code(xs,ys,id),_,xs,S.rows(ys))
  %mode : Request(s,_,P.code(xs,ys,id),P.policy(q),xs,S.rows(ys))
  %source : Request(_,P.mode(q),P.code(xs,ys,id),P.policy(q),xs,S.rows(ys))
  assigned(q,xs,ys,id,P.code(xs,ys,id),{==},H.shape(xs,ys,id))
