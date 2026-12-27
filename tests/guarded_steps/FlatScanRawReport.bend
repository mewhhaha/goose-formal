import Base
import ./FlatScanArmTrace.bend as D
import ./FlatScanPath.bend as P
import ./FlatScanRawAnswers.bend as A
import ./FlatScanRawFrame.bend as E
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawQuery.bend as Q
import ./FlatScanRawRegion.bend as G
import ./FlatScanRawTurn.bend as U
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanTarget.bend as O
import ./FlatScanVisit.bend as V
import ./FrameRows.bend as H
import ./RegionCache.bend as C
import ./RegionLoop.bend as L
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def frame(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),
          +u: K.Rows(),+v: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          +r: C.Reply,owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),
          ran: A.Returned(fr,a,xs,ys,ls,j,m,n,L.end(r)),kept: H.Kept(S.rows(R.initial(a)),r)) ->
  A.CallTurn(P.after_frame(O.ops(im,fx,wd,fr)),fr,a,xs,ys,ls,i,j,b,m,n,Z.framed(u,v,ys,r)):
  match r:
    case C.Failed{}: A.fault(P.after_frame(O.ops(im,fx,wd,fr)),fr,a,xs,ys,ls,j,m,n,ran)
    case C.Width{+w,+zs}:
      +left = Q.call(P.after_frame(O.ops(im,fx,wd,fr)),fr,a,xs,ys,ls,j,m,n)
      +right = E.done(a,I.row(a,xs,ls,j),zs,P.element(zs,I.key(xs,j)),w)
      %Equal.sym(W.Flow,left,right,E.measured(im,fx,wd,fr,a,xs,ys,ls,j,m,n,w,zs,owner,alias,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.compare(V.next(xs,j),b,zs,I.key(xs,j),w))
      U.frame(a,xs,ls,i,j,b,zs,w,live,kept)

def width(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),
          +u: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          +r: C.Reply,+owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          +alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),
          ran: A.Returned(wd,a,xs,ys,ls,j,m,n,L.end(r)),kept: H.Kept(S.rows(R.initial(a)),r),
          next: A.FrameAnswer(fr,a,mode,xs,ls,j,m,n)) ->
  A.CallTurn(P.after_width(O.ops(im,fx,wd,fr)),wd,a,xs,ys,ls,i,j,b,m,n,Z.width(mode,xs,I.key(xs,j),u,ys,r)):
  match r:
    case C.Failed{}: A.fault(P.after_width(O.ops(im,fx,wd,fr)),wd,a,xs,ys,ls,j,m,n,ran)
    case C.Width{1n+ +w,+zs}:
      +left = Q.call(P.after_width(O.ops(im,fx,wd,fr)),wd,a,xs,ys,ls,j,m,n)
      +right = Y.stop(I.row(a,xs,ls,j),zs)
      %Equal.sym(W.Flow,left,right,G.width(im,fx,wd,fr,a,xs,ys,ls,j,m,n,1n+w,zs,owner,alias,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.Finished{V.next(xs,j),b,False{},zs})
      U.stop(P.owner(a,xs),I.row(a,xs,ls,j),i,V.next(xs,j),b,zs,U.moved(a,xs,ls,i,j,b,live))
    case C.Width{0n,+zs}:
      +c = O.ops(im,fx,wd,fr)
      +left = Q.call(P.after_width(c),wd,a,xs,ys,ls,j,m,n)
      +right = Q.call(P.after_frame(c),fr,a,xs,zs,ls,j,m,n)
      +k = I.key(xs,j)
      +id = Z.element(zs,k)
      +result = Z.frame(mode,xs,zs,id)
      +len : {S.rows(zs) == S.rows(R.initial(a)) : Nat} = kept
      %Equal.sym(W.Flow,left,right,G.width(im,fx,wd,fr,a,xs,ys,ls,j,m,n,0n,zs,owner,alias,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.decide(k,V.next(xs,j),b,Z.framed(u,ys,zs,result)))
      frame(im,fx,wd,fr,a,xs,u,ys,zs,ls,i,j,b,m,n,result,owner,alias,live,next(zs,len),
        H.moved(S.rows(R.initial(a)),zs,result,len,D.kept(mode,xs,zs,id)))
