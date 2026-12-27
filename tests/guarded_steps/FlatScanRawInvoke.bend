import Base
import ./FlatScanPath.bend as P
import ./FlatScanRawAnswers.bend as A
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawQuery.bend as Q
import ./FlatScanRawRegion.bend as G
import ./FlatScanRawReport.bend as E
import ./FlatScanRawTurn.bend as U
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanTarget.bend as O
import ./FlatScanVisit.bend as V
import ./FrameRows.bend as H
import ./FrameRule.bend as D
import ./ImageTypeRule.bend as X
import ./MemoFlagPublish.bend as B
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailCount.bend as L
import ./TailRule.bend as K
import ./Wasm.bend as W

def fixed(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),
          +ys: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          +r: X.Reply,+owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          +alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),
          ran: A.Returned(fx,a,xs,ys,ls,j,m,n,B.end(r)),kept: L.Count(S.rows(R.initial(a)),r),
          third: A.WidthAnswer(wd,a,mode,xs,ls,j,m,n),fourth: A.FrameAnswer(fr,a,mode,xs,ls,j,m,n)) ->
  A.CallTurn(P.after_fixed(O.ops(im,fx,wd,fr)),fx,a,xs,ys,ls,i,j,b,m,n,Z.fixed(mode,xs,I.key(xs,j),ys,r)):
  match r:
    case X.Failed{}: A.fault(P.after_fixed(O.ops(im,fx,wd,fr)),fx,a,xs,ys,ls,j,m,n,ran)
    case X.Flagged{False{},+zs}:
      +left = Q.call(P.after_fixed(O.ops(im,fx,wd,fr)),fx,a,xs,ys,ls,j,m,n)
      +right = Y.stop(I.row(a,xs,ls,j),zs)
      %Equal.sym(W.Flow,left,right,G.fixed(im,fx,wd,fr,a,xs,ys,ls,j,m,n,False{},zs,owner,alias,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.Finished{V.next(xs,j),b,False{},zs})
      U.stop(P.owner(a,xs),I.row(a,xs,ls,j),i,V.next(xs,j),b,zs,U.moved(a,xs,ls,i,j,b,live))
    case X.Flagged{True{},+zs}:
      +c = O.ops(im,fx,wd,fr)
      +left = Q.call(P.after_fixed(c),fx,a,xs,ys,ls,j,m,n)
      +right = Q.call(P.after_width(c),wd,a,xs,zs,ls,j,m,n)
      +k = I.key(xs,j)
      +id = Z.element(zs,k)
      +result = D.width(mode,xs,zs,id)
      +len : {S.rows(zs) == S.rows(R.initial(a)) : Nat} = kept
      %Equal.sym(W.Flow,left,right,G.fixed(im,fx,wd,fr,a,xs,ys,ls,j,m,n,True{},zs,owner,alias,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.decide(k,V.next(xs,j),b,Z.width(mode,xs,k,ys,zs,result)))
      E.width(im,fx,wd,fr,a,mode,xs,ys,zs,ls,i,j,b,m,n,result,owner,alias,live,third(zs,len),
        H.moved(S.rows(R.initial(a)),zs,result,len,H.width(mode,xs,zs,id)),fourth)

def image(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),
          +ys: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
          +r: X.Reply,+owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          +alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),
          ran: A.Returned(im,a,xs,ys,ls,j,m,n,B.end(r)),kept: L.Count(S.rows(R.initial(a)),r),
          second: A.FixedAnswer(fx,a,mode,xs,ls,j,m,n),third: A.WidthAnswer(wd,a,mode,xs,ls,j,m,n),
          fourth: A.FrameAnswer(fr,a,mode,xs,ls,j,m,n)) ->
  A.CallTurn(P.after_image(O.ops(im,fx,wd,fr)),im,a,xs,ys,ls,i,j,b,m,n,Z.image(mode,xs,I.key(xs,j),r)):
  match r:
    case X.Failed{}: A.fault(P.after_image(O.ops(im,fx,wd,fr)),im,a,xs,ys,ls,j,m,n,ran)
    case X.Flagged{True{},+zs}:
      +left = Q.call(P.after_image(O.ops(im,fx,wd,fr)),im,a,xs,ys,ls,j,m,n)
      +right = Q.pass(I.row(a,xs,ls,j),zs)
      %Equal.sym(W.Flow,left,right,Q.image(im,fx,wd,fr,a,xs,ys,ls,j,m,n,True{},zs,owner,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.More{V.next(xs,j),True{},zs})
      U.pass(P.owner(a,xs),I.row(a,xs,ls,j),i,V.next(xs,j),b,zs,U.moved(a,xs,ls,i,j,b,live))
    case X.Flagged{False{},+zs}:
      +c = O.ops(im,fx,wd,fr)
      +left = Q.call(P.after_image(c),im,a,xs,ys,ls,j,m,n)
      +right = Q.call(P.after_fixed(c),fx,a,xs,zs,ls,j,m,n)
      +k = I.key(xs,j)
      +id = Z.element(zs,k)
      +result = K.fixed(mode,xs,zs,id)
      +len : {S.rows(zs) == S.rows(R.initial(a)) : Nat} = kept
      %Equal.sym(W.Flow,left,right,Q.image(im,fx,wd,fr,a,xs,ys,ls,j,m,n,False{},zs,owner,ran)) :
        T.Turn(_,P.owner(a,xs),i,Z.decide(k,V.next(xs,j),b,Z.fixed(mode,xs,k,zs,result)))
      fixed(im,fx,wd,fr,a,mode,xs,zs,ls,i,j,b,m,n,result,owner,alias,live,second(zs,len),
        L.fixed(S.rows(R.initial(a)),mode,xs,id)(zs,len),third,fourth)

def count(+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,same: A.Count(a,ys)) ->
  L.Count(S.rows(R.initial(a)),D.imaged(mode,xs,ys,id)):
  %same : L.Count(_,D.imaged(mode,xs,ys,id))
  H.imaged(mode,xs,ys,id)

# On the selected reference arm, derive the action from each call
# actually reached. A trap leaves all later continuations untouched.
def execute(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),
            +ys: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
            live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),+same: A.Count(a,ys),
            first: A.ImageAnswer(im,a,mode,xs,ls,j,m,n),second: A.FixedAnswer(fx,a,mode,xs,ls,j,m,n),
            third: A.WidthAnswer(wd,a,mode,xs,ls,j,m,n),fourth: A.FrameAnswer(fr,a,mode,xs,ls,j,m,n)) ->
  T.Turn(Y.active(O.ops(im,fx,wd,fr),I.row(a,xs,ls,j),ys,m,n),P.owner(a,xs),i,
    Z.select(mode,xs,ys,j,b,Z.Reference{})):
  (+owner,key,next,flag,ok,+alias,base) = live
  +c = O.ops(im,fx,wd,fr)
  +id = Z.element(ys,I.key(xs,j))
  +left = Y.active(c,I.row(a,xs,ls,j),ys,m,n)
  +right = Q.call(P.after_image(c),im,a,xs,ys,ls,j,m,n)
  %Equal.sym(W.Flow,left,right,Q.start(im,fx,wd,fr,a,xs,ys,ls,j,m,n,owner)) :
    T.Turn(_,P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,Z.Reference{}))
  image(im,fx,wd,fr,a,mode,xs,ys,ls,i,j,b,m,n,D.imaged(mode,xs,ys,id),owner,alias,
    (owner,key,next,flag,ok,alias,base),first(ys,same),count(a,mode,xs,ys,id,same),second,third,fourth)
