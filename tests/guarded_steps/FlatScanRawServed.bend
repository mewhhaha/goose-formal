import Base
import ./Target.bend as V
import ./CodeSplit.bend as A
import ./FlatScanBudget.bend as D
import ./FlatScanCalls.bend as C
import ./FlatScanEntry.bend as M
import ./FlatScanRawBodies.bend as B
import ./FlatScanRawKit.bend as Y
import ./FlatScanRawLink.bend as J
import ./FlatScanRawMachine.bend as Q
import ./FlatScanRawPending.bend as P
import ./FlatScanRawSupply.bend as U
import ./FlatScanReach.bend as L
import ./FlatScanRestarted.bend as H
import ./FlatScanRule.bend as Z
import ./FrameEnum.bend as E
import ./FrameLinked.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailCall.bend as T
import ./TailRule.bend as K
import ./Wasm.bend as W

# Importing Target first gives each S.apply specialization the same
# name as in the two byte proofs. The test compares them verbatim.

def Serve(count: Nat,c: C.Code,a: R.ABI,+xs: K.Rows(),i: Nat,+m: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool ->
    P.Offered(count,c,a,T.mode(m),xs,i,m,1n+S.rows(xs),ys,j,b)

def current(+c: C.Code,+a: R.ABI,+xs: K.Rows(),+m: Nat,+r: Z.Route,
            queries: U.Queries(c,a,T.mode(m),xs,m,1n+S.rows(xs))) ->
  U.Required(c,a,T.mode(m),xs,m,1n+S.rows(xs),r):
  match r:
    case Z.Reference{}: queries
    case Z.EndScan{}: Unit{}
    case Z.Invalid{}: Unit{}
    case Z.Skip{}: Unit{}
    case Z.Stop{}: Unit{}

def later(+count: Nat,+c: C.Code,+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+r: Z.Action,
          rest: Serve(count,c,a,xs,i,m)) ->
  H.Follow(r,+zs => +j => +b => P.Offered(count,c,a,T.mode(m),xs,i,m,1n+S.rows(xs),zs,j,b)):
  match r:
    case Z.More{+j,+b,+zs}: rest(zs,j,b)
    case Z.Finished{j,b,ok,zs}: Unit{}
    case Z.Fault{}: Unit{}

def step(+count: Nat,+c: C.Code,+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,
         queries: U.Queries(c,a,T.mode(m),xs,m,1n+S.rows(xs)),rest: Serve(count,c,a,xs,i,m)) ->
  Serve(1n+count,c,a,xs,i,m):
  +ys => +j => +b =>
    (current(c,a,xs,m,Z.route(xs,ys,j),queries),
     later(count,c,a,xs,i,m,Z.step(T.mode(m),xs,ys,j,b),rest))

# Construct the four child contracts for every reached reference.
# A break or a fault consumes no contracts from subsequent visits.
def available(+count: Nat,+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+k: F.Kit,+same: E.Linked(a,xs,k)) ->
  Serve(count,Y.installed(1n+S.rows(R.initial(a)),S.rows(xs),k),a,xs,i,m):
  match count:
    case 0n: +ys => +j => +b => Unit{}
    case 1n+ +rest:
      step(rest,Y.installed(1n+S.rows(R.initial(a)),S.rows(xs),k),a,xs,i,m,Q.queries(a,xs,m,k,same),
        available(rest,a,xs,i,m,k,same))

def Attached(+a: R.ABI,+xs: K.Rows(),child: W.Code) -> Data:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +v = S.rows(xs)
  {B.bodies(xs,ys,child) == Y.installed(d,v,F.kit(d,v)) : C.Code}

def offered(+count: Nat,+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+ys: K.Rows(),+j: Nat,+b: Bool,
            +child: W.Code,linked: {B.bodies(xs,R.initial(a),child) ==
              Y.installed(1n+S.rows(R.initial(a)),S.rows(xs),F.kit(1n+S.rows(R.initial(a)),S.rows(xs))) : C.Code}) ->
  P.Offered(count,B.bodies(xs,R.initial(a),child),a,T.mode(m),xs,i,m,1n+S.rows(xs),ys,j,b):
  +ts = R.initial(a)
  +d : Nat = 1n+S.rows(ts)
  +v = S.rows(xs)
  +k = F.kit(d,v)
  %Equal.sym(C.Code,B.bodies(xs,ts,child),Y.installed(d,v,k),linked) :
    P.Offered(count,_,a,T.mode(m),xs,i,m,1n+v,ys,j,b)
  available(count,a,xs,i,m,k,{==})(ys,j,b)

def pending(+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+ys: K.Rows(),+j: Nat,+b: Bool,
            +child: W.Code,linked: Attached(a,xs,child),
            size: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  L.Pending(1n+S.rows(xs),A.after(4n,J.input(a,xs,child)),T.mode(m),R.owner(a,xs),
            xs,i,m,1n+S.rows(xs),ys,j,b):
  +n : Nat = 1n+S.rows(xs)
  J.reference(n,child,a,T.mode(m),xs,i,m,n,ys,j,b,size,
    offered(n,a,xs,i,m,ys,j,b,child,linked))

# Run the loop of the linked caller at its actual frame and helper pair.
# The shared locals and row count are the field entry invariants.
def actual(+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
           live: H.Live(ls,R.owner(a,xs),i,j,b,True{}),
           size: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  H.Done(H.visit(D.scan(M.link(xs,R.initial(a),
           M.pair(xs,R.initial(a),V.target2816(),V.helper(),V.callee2816(),V.callee2817(),V.queries()))),ls,ys,m,1n+S.rows(xs)),
         R.owner(a,xs),i,Z.walk(1n+S.rows(xs),T.mode(m),xs,ys,j,b)):
  +ts = R.initial(a)
  +child = M.pair(xs,ts,V.target2816(),V.helper(),V.callee2816(),V.callee2817(),V.queries())
  J.actual(child,a,T.mode(m),xs,i,m,ys,j,b,ls,live,size,
    offered(1n+S.rows(xs),a,xs,i,m,ys,j,b,child,Y.actual(xs,ts)))
