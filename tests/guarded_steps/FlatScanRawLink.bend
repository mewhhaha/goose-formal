import Base
import ./CodeSplit.bend as A
import ./FlatScanBudget.bend as D
import ./FlatScanCalls.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanOuter.bend as O
import ./FlatScanPath.bend as P
import ./FlatScanRawBodies.bend as B
import ./FlatScanRawPending.bend as V
import ./FlatScanRawSimple.bend as H
import ./FlatScanReach.bend as L
import ./FlatScanRestarted.bend as U
import ./FlatScanRule.bend as Z
import ./FlatScanWalk.bend as G
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

def schedule(+k: Nat,+code: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat) ->
  V.Prepare(k,code,a,mode,xs,i,m,n):
  match code:
    case C.Bodies{+im,+fx,+wd,+fr}: V.prepare(k,im,fx,wd,fr,a,mode,xs,i,m,n)

def input(+a: R.ABI,+xs: K.Rows(),child: W.Code) -> W.Code:
  O.ops(xs,R.initial(a),T.code(),T.target2816(),T.queries(),child)

def exact(+k: Nat,+child: W.Code,+code: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
          +ys: K.Rows(),+j: Nat,+b: Bool,
          shape: {input(a,xs,child) == C.ops(code) : W.Code},
          size: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          supplied: V.Offered(k,code,a,mode,xs,i,m,n,ys,j,b)) ->
  L.Pending(k,A.after(4n,input(a,xs,child)),mode,R.owner(a,xs),xs,i,m,n,ys,j,b):
  %Equal.sym(W.Code,input(a,xs,child),C.ops(code),shape) :
    L.Pending(k,A.after(4n,_),mode,R.owner(a,xs),xs,i,m,n,ys,j,b)
  %Equal.sym(W.Slot,R.owner(a,xs),P.owner(a,xs),B.owner(a,xs)) :
    L.Pending(k,A.after(4n,C.ops(code)),mode,_,xs,i,m,n,ys,j,b)
  schedule(k,code,a,mode,xs,i,m,n)(ys,j,b,size,supplied)

def reference(+k: Nat,+child: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
              +ys: K.Rows(),+j: Nat,+b: Bool,
              size: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
              supplied: V.Offered(k,B.bodies(xs,R.initial(a),child),a,mode,xs,i,m,n,ys,j,b)) ->
  L.Pending(k,A.after(4n,input(a,xs,child)),mode,R.owner(a,xs),xs,i,m,n,ys,j,b):
  +ts = R.initial(a)
  exact(k,child,B.bodies(xs,ts,child),a,mode,xs,i,m,n,ys,j,b,B.shape(xs,ts,child),size,supplied)

def plain(+k: Nat,+child: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
          +ys: K.Rows(),+j: Nat,+b: Bool,
          size: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          simple: G.Holds(G.simple(k,xs,ys,j))) ->
  L.Pending(k,A.after(4n,input(a,xs,child)),mode,R.owner(a,xs),xs,i,m,n,ys,j,b):
  +code = B.bodies(xs,R.initial(a),child)
  reference(k,child,a,mode,xs,i,m,n,ys,j,b,size,H.supply(k,code,a,mode,xs,i,m,n)(ys,j,b,simple))

# The complete loop under its original visit budget. Admission of
# the child queries is required only on a reached reference.
def actual(+child: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,
           +ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
           live: U.Live(ls,R.owner(a,xs),i,j,b,True{}),
           size: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           supplied: V.Offered(1n+S.rows(xs),B.bodies(xs,R.initial(a),child),a,mode,xs,i,m,1n+S.rows(xs),ys,j,b)) ->
  U.Done(U.visit(D.scan(E.link(xs,R.initial(a),child)),ls,ys,m,1n+S.rows(xs)),
         R.owner(a,xs),i,Z.walk(1n+S.rows(xs),mode,xs,ys,j,b)):
  +n : Nat = 1n+S.rows(xs)
  L.actual(xs,R.initial(a),child,mode,R.owner(a,xs),i,m,ys,j,b,ls,live,
    reference(n,child,a,mode,xs,i,m,n,ys,j,b,size,supplied))

def simple(+child: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+i: Nat,+m: Nat,
           +ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
           live: U.Live(ls,R.owner(a,xs),i,j,b,True{}),
           size: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           path: G.Holds(G.simple(1n+S.rows(xs),xs,ys,j))) ->
  U.Done(U.visit(D.scan(E.link(xs,R.initial(a),child)),ls,ys,m,1n+S.rows(xs)),
         R.owner(a,xs),i,Z.walk(1n+S.rows(xs),mode,xs,ys,j,b)):
  +n : Nat = 1n+S.rows(xs)
  L.actual(xs,R.initial(a),child,mode,R.owner(a,xs),i,m,ys,j,b,ls,live,
    plain(n,child,a,mode,xs,i,m,n,ys,j,b,size,path))
