import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawMove.bend as J
import ./FlatScanRawRoute.bend as G
import ./FlatScanRawSwitch.bend as H
import ./FlatScanReach.bend as L
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanSignedGate.bend as N
import ./FlatScanTarget.bend as Q
import ./FlatScanVisit.bend as V
import ./Semantics.bend as S
import ./Signed.bend as B
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def repeat(+on: Bool,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+j: Nat,+b: Bool,
           live: T.Live(ls,P.owner(a,xs),i,j,b,True{})) ->
  T.Turn(Bool.pick(W.Flow,on,W.Jump{0n,I.row(a,xs,ls,j),R.state(ys)},W.Jump{0n,J.moved(a,xs,ls,j),R.state(ys)}),
    P.owner(a,xs),i,Z.More{V.next(xs,j),b,ys}):
  match on:
    case True{}:
      (owner,key,_,flag,ok,alias,base) = live
      (I.row(a,xs,ls,j),{==},owner,key,{==},flag,ok,alias,base)
    case False{}:
      (owner,key,_,flag,ok,alias,base) = live
      (J.moved(a,xs,ls,j),{==},owner,key,{==},flag,ok,alias,base)

def stop(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+j: Nat,+b: Bool,
         live: T.Live(ls,P.owner(a,xs),i,j,b,True{})) ->
  T.Turn(Y.stop(I.row(a,xs,ls,j),ys),P.owner(a,xs),i,Z.Finished{V.next(xs,j),b,False{},ys}):
  (owner,key,_,flag,_,alias,base) = live
  (Y.rejected(I.row(a,xs,ls,j)),{==},owner,key,{==},flag,{==},alias,base)

# The remaining proof starts at the selected reference arm, before
# the first query. Invalid rows, padding, scalars and breaks need none.
def Requested(+c: W.Code,+a: R.ABI,mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
              +j: Nat,+b: Bool,m: Nat,n: Nat,r: Z.Route) -> Type:
  match r:
    case Z.Reference{}:
      @+ls: W.Locals -> @live: T.Live(ls,P.owner(a,xs),i,j,b,True{}) ->
        T.Turn(H.active(c,a,xs,ys,ls,j,m,n),P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,Z.Reference{}))
    case _: Unit

def choose(+c: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
           +ls: W.Locals,+j: Nat,+b: Bool,+m: Nat,+n: Nat,+r: Z.Route,
           live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),supplied: Requested(c,a,mode,xs,ys,i,j,b,m,n,r)) ->
  T.Turn(G.pick(r,W.Jump{1n,ls,R.state(ys)},H.back(a,xs,ys,ls,j),Y.stop(I.row(a,xs,ls,j),ys),
    H.active(c,a,xs,ys,ls,j,m,n)),P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,r)):
  match r:
    case Z.Invalid{}: {==}
    case Z.EndScan{}: (ls,{==},live)
    case Z.Skip{}: repeat(D.active(P.row(xs,j)),a,xs,ys,i,ls,j,b,live)
    case Z.Stop{}: stop(a,xs,ys,i,ls,j,b,live)
    case Z.Reference{}: supplied(ls,live)

def positive(+c: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
             +ls: W.Locals,+j: Nat,+b: Bool,+m: Nat,+n: Nat,+on: Bool,
             live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),
             supplied: Requested(c,a,mode,xs,ys,i,j,b,m,n,Bool.pick(Z.Route,on,V.enter(xs,ys,j),Z.EndScan{}))) ->
  N.Need(on,H.reply(a,xs,ys,ls,j,H.active(c,a,xs,ys,ls,j,m,n)),P.owner(a,xs),i,
    Z.select(mode,xs,ys,j,b,V.enter(xs,ys,j))):
  match on:
    case False{}: Unit{}
    case True{}: choose(c,a,mode,xs,ys,i,ls,j,b,m,n,V.enter(xs,ys,j),live,supplied)

def one(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,
          +xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          same: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          supplied: Requested(Q.ops(im,fx,wd,fr),a,mode,xs,ys,i,j,b,m,n,Z.route(xs,ys,j)),
          +ls: W.Locals,live: T.Live(ls,P.owner(a,xs),i,j,b,True{})) ->
  N.Need(Cmp.is_ge(B.compare32(j,0n)),T.visit(A.after(4n,Q.ops(im,fx,wd,fr)),ls,ys,m,n),P.owner(a,xs),i,
    Z.select(mode,xs,ys,j,b,V.enter(xs,ys,j))):
  (p,key,at,flag,ok,saved,base) = live
  +owner : {W.get(ls,0n) == P.owner(a,xs) : W.Slot} = p
  +cur : {W.get(ls,5n) == W.Full32{j} : W.Slot} = at
  +alias : {W.get(ls,8n) == W.Flag{False{}} : W.Slot} = saved
  +c = Q.ops(im,fx,wd,fr)
  +on = Cmp.is_ge(B.compare32(j,0n))
  +f = T.visit(A.after(4n,c),ls,ys,m,n)
  +g = H.reply(a,xs,ys,ls,j,H.active(c,a,xs,ys,ls,j,m,n))
  %Equal.sym(W.Flow,f,g,H.execute(im,fx,wd,fr,a,xs,ys,ls,j,m,n,owner,cur,alias,same)) :
    N.Need(on,_,P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,V.enter(xs,ys,j)))
  positive(c,a,mode,xs,ys,i,ls,j,b,m,n,on,(owner,key,cur,flag,ok,alias,base),
    %V.gate(xs,ys,j) : Requested(c,a,mode,xs,ys,i,j,b,m,n,_)
    supplied)

def visit(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,
          +xs: K.Rows(),+ys: K.Rows(),+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          same: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          supplied: Requested(Q.ops(im,fx,wd,fr),a,mode,xs,ys,i,j,b,m,n,Z.route(xs,ys,j))) ->
  L.Visit(A.after(4n,Q.ops(im,fx,wd,fr)),mode,P.owner(a,xs),xs,i,m,n,ys,j,b):
  +ls => live => one(im,fx,wd,fr,a,mode,xs,ys,i,j,b,m,n,same,supplied,ls,live)
