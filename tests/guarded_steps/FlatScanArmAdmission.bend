import Base
import ./FlatScanArmBridge.bend as B
import ./FlatScanArmCount.bend as C
import ./FlatScanArmWalk.bend as W
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./Semantics.bend as S
import ./TailRule.bend as K

# A completed walk only visits successful reference calls. A false
# predicate can break the walk and still be a successful call.
def complete(a: Z.Action) -> Bool:
  match a:
    case Z.Finished{j,b,ok,zs}: True{}
    case _: False{}

# In a checked run, graph refusal can precede the actual call. Plain
# execution has no graph check, so a failed reply is a genuine fault.
def admitted(m: K.Mode,a: Z.Action) -> Bool:
  match m:
    case K.Checked{}: complete(a)
    case K.Plain{p}: True{}

def Allowed(+m: K.Mode,r: Z.Calls) -> Type:
  match r:
    case Z.Failed{}: {m == K.Plain{K.policy(m)} : K.Mode}
    case _: Unit

def plain(+m: K.Mode,ok: {admitted(m,Z.Fault{}) == True{} : Bool}) ->
  {m == K.Plain{K.policy(m)} : K.Mode}:
  match m:
    case K.Checked{}: Empty.absurd({K.Checked{} == K.Plain{S.Exact{}} : K.Mode},L.impossible(ok))
    case K.Plain{p}: {==}

def necessary(+n: Nat,+m: K.Mode,+xs: K.Rows(),+j: Nat,+b: Bool,+k: Nat,+r: Z.Calls,
              done: {admitted(m,W.resume(n,m,xs,Z.decide(k,j,b,r))) == True{} : Bool}) ->
  Allowed(m,r):
  match r:
    case Z.Failed{}: plain(m,done)
    case Z.Image{a}: Unit{}
    case Z.Unfixed{a,u}: Unit{}
    case Z.Region{a,u,w,c}: Unit{}
    case Z.Frame{a,u,c,w,d}: Unit{}

def Provide(s: Bool,+m: K.Mode,x: G.Expr,p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+k: Nat) -> Type:
  +r = Z.calls(m,xs,ys,k)
  @ok: Allowed(m,r) -> B.Supplied(s,x,p,xs,ys,k,r)

def required(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+r: Z.Route,
             done: {admitted(m,W.resume(n,m,xs,Z.select(m,xs,ys,j,b,r))) == True{} : Bool},
             provide: Provide(s,m,x,p,xs,ys,B.index(xs,j))) ->
  B.Want(s,x,p,m,xs,ys,j,r):
  match r:
    case Z.Invalid{}: Unit{}
    case Z.EndScan{}: Unit{}
    case Z.Skip{}: Unit{}
    case Z.Stop{}: Unit{}
    case Z.Reference{}:
      +k = B.index(xs,j)
      provide(necessary(n,m,xs,V.next(xs,j),b,k,Z.calls(m,xs,ys,k),done))

def Rest(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),len: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @+same: {S.rows(ys) == len : Nat} ->
    @+done: {admitted(m,Z.walk(n,m,xs,ys,j,b)) == True{} : Bool} -> W.Ready(s,n,m,x,p,xs,ys,j,b)

def pass(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+len: Nat,
         +ys: K.Rows(),+zs: K.Rows(),+j: Nat,+b: Bool,+a: Z.Action,
         count: {S.rows(ys) == len : Nat},more: {a == Z.More{j,b,zs} : Z.Action},rest: Rest(s,n,m,x,p,xs,len)) ->
  @kept: C.Kept(S.rows(ys),a) -> @+done: {admitted(m,W.resume(n,m,xs,a)) == True{} : Bool} ->
    W.Ready(s,n,m,x,p,xs,zs,j,b):
  %Equal.sym(Z.Action,a,Z.More{j,b,zs},more) :
    @kept: C.Kept(S.rows(ys),_) -> @+done: {admitted(m,W.resume(n,m,xs,_)) == True{} : Bool} ->
      W.Ready(s,n,m,x,p,xs,zs,j,b)
  kept => +done => rest(zs,j,b,Equal.trans(Nat,S.rows(zs),S.rows(ys),len,kept,count),done)

def step(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+len: Nat,
         +ys: K.Rows(),+j: Nat,+b: Bool,+count: {S.rows(ys) == len : Nat},
         +done: {admitted(m,Z.walk(1n+n,m,xs,ys,j,b)) == True{} : Bool},
         provide: Provide(s,m,x,p,xs,ys,B.index(xs,j)),rest: Rest(s,n,m,x,p,xs,len)) ->
  W.Ready(s,1n+n,m,x,p,xs,ys,j,b):
  +r = Z.route(xs,ys,j)
  (required(s,n,m,x,p,xs,ys,j,b,r,done,provide),
   +zs => +l => +a => more =>
     pass(s,n,m,x,p,xs,len,ys,zs,l,a,Z.step(m,xs,ys,j,b),count,more,rest)(
       C.select(m,xs,ys,j,b,r),done))
