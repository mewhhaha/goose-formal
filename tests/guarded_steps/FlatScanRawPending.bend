import Base
import ./CodeSplit.bend as A
import ./FlatScanArmCount.bend as C
import ./FlatScanCalls.bend as E
import ./FlatScanPath.bend as P
import ./FlatScanRawSupply.bend as U
import ./FlatScanRawVisit.bend as V
import ./FlatScanReach.bend as L
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanTarget.bend as Q
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def Offered(k: Nat,+c: E.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool) -> Type:
  match k:
    case 0n: Unit
    case 1n+ +rest:
      U.Required(c,a,mode,xs,m,n,Z.route(xs,ys,j)) &
      T.Follow(Z.step(mode,xs,ys,j,b),+zs => +l => +r => Offered(rest,c,a,mode,xs,i,m,n,zs,l,r))

def Prepare(+k: Nat,+c: E.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @same: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
    @given: Offered(k,c,a,mode,xs,i,m,n,ys,j,b) ->
      L.Pending(k,A.after(4n,E.ops(c)),mode,P.owner(a,xs),xs,i,m,n,ys,j,b)

def later(+k: Nat,+c: E.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
          +len: Nat,+r: Z.Action,same: {len == S.rows(R.initial(a)) : Nat},kept: C.Kept(len,r),
          held: T.Follow(r,+zs => +l => +b => Offered(k,c,a,mode,xs,i,m,n,zs,l,b)),
          rest: Prepare(k,c,a,mode,xs,i,m,n)) ->
  T.Follow(r,+zs => +l => +b => L.Pending(k,A.after(4n,E.ops(c)),mode,P.owner(a,xs),xs,i,m,n,zs,l,b)):
  match r:
    case Z.More{+j,+b,+zs}: rest(zs,j,b,Equal.trans(Nat,S.rows(zs),len,S.rows(R.initial(a)),kept,same),held)
    case Z.Finished{j,b,ok,zs}: Unit{}
    case Z.Fault{}: Unit{}

def step(+k: Nat,+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,
         +xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,+ys: K.Rows(),+j: Nat,+b: Bool,
         +same: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         given: Offered(1n+k,E.Bodies{im,fx,wd,fr},a,mode,xs,i,m,n,ys,j,b),
         rest: Prepare(k,E.Bodies{im,fx,wd,fr},a,mode,xs,i,m,n)) ->
  L.Pending(1n+k,A.after(4n,Q.ops(im,fx,wd,fr)),mode,P.owner(a,xs),xs,i,m,n,ys,j,b):
  (now,held) = given
  +code : E.Code = E.Bodies{im,fx,wd,fr}
  (V.visit(im,fx,wd,fr,a,mode,xs,ys,i,j,b,m,n,same,
     U.asked(code,a,mode,xs,ys,i,j,b,m,n,Z.route(xs,ys,j),same,now)),
   later(k,code,a,mode,xs,i,m,n,S.rows(ys),Z.step(mode,xs,ys,j,b),same,
     C.select(mode,xs,ys,j,b,Z.route(xs,ys,j)),held,rest))

# Use the row count returned by every reached call. A break and a
# fault discard all future obligations even if the visit budget remains.
def prepare(+k: Nat,+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,
            +xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat) ->
  Prepare(k,E.Bodies{im,fx,wd,fr},a,mode,xs,i,m,n):
  match k:
    case 0n: +ys => +j => +b => _ => _ => Unit{}
    case 1n+ +rest: +ys => +j => +b => same => given =>
      step(rest,im,fx,wd,fr,a,mode,xs,i,m,n,ys,j,b,same,given,prepare(rest,im,fx,wd,fr,a,mode,xs,i,m,n))
