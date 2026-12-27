import Base
import ./FlatScanRawPending.bend as A
import ./FlatScanCalls.bend as C
import ./FlatScanRawSupply.bend as U
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as G
import ./FlatScanWalk.bend as H
import ./SizeReturn.bend as R
import ./TailRule.bend as K

def Supply(k: Nat,c: C.Code,a: R.ABI,mode: K.Mode,+xs: K.Rows(),i: Nat,m: Nat,n: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @plain: H.Holds(H.simple(k,xs,ys,j)) ->
    A.Offered(k,c,a,mode,xs,i,m,n,ys,j,b)

def Answer(+k: Nat,+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
           +ys: K.Rows(),+j: Nat,+b: Bool,+r: Z.Route) -> Type:
  U.Required(c,a,mode,xs,m,n,r) &
  T.Follow(Z.select(mode,xs,ys,j,b,r),+zs => +l => +v => A.Offered(k,c,a,mode,xs,i,m,n,zs,l,v))

def step(+k: Nat,+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
         +ys: K.Rows(),+j: Nat,+b: Bool,+r: Z.Route,plain: H.Holds(H.allowed(r,H.simple(k,xs,ys,G.next(xs,j)))),
         rest: Supply(k,c,a,mode,xs,i,m,n)) ->
  Answer(k,c,a,mode,xs,i,m,n,ys,j,b,r):
  match r:
    case Z.Invalid{}: (Unit{},Unit{})
    case Z.EndScan{}: (Unit{},Unit{})
    case Z.Stop{}: (Unit{},Unit{})
    case Z.Skip{}: (Unit{},rest(ys,G.next(xs,j),b,plain))
    case Z.Reference{}: Empty.absurd(Answer(k,c,a,mode,xs,i,m,n,ys,j,b,Z.Reference{}),plain)

# No premise about field execution is needed on paths which never
# reach a reference. This includes padding before a break or fault.
def supply(+k: Nat,+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat) ->
  Supply(k,c,a,mode,xs,i,m,n):
  match k:
    case 0n: +ys => +j => +b => _ => Unit{}
    case 1n+ +rest: +ys => +j => +b => plain =>
      step(rest,c,a,mode,xs,i,m,n,ys,j,b,Z.route(xs,ys,j),plain,supply(rest,c,a,mode,xs,i,m,n))
