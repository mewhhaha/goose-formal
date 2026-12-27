import Base
import ./FlatScanRawAnswers.bend as A
import ./FlatScanRawBodies.bend as B
import ./FlatScanRawIndex.bend as J
import ./FlatScanRawKit.bend as Y
import ./FlatScanRawSupply.bend as U
import ./FlatScanRule.bend as Z
import ./FrameEnum.bend as E
import ./FrameInduction.bend as I
import ./FrameLinked.bend as H
import ./FrameRule.bend as F
import ./FrameSearch.bend as Q
import ./MemoFlagPublish.bend as D
import ./RegionLoop.bend as L
import ./Semantics.bend as S
import ./SizeClass.bend as G
import ./SizeProbe.bend as V
import ./SizeReturn.bend as R
import ./TailCall.bend as T
import ./TailCode.bend as M
import ./TailReply.bend as WQ
import ./TailRule.bend as K
import ./Wasm.bend as W

def input(a: R.ABI,xs: K.Rows(),ys: K.Rows(),id: Nat) -> W.Flow:
  R.start(V.params(False{},R.owner(a,xs),id,W.BaseLocals{}),ys)

# A child call installs local 1 before local 0. The table can include
# writes made by earlier queries during this field visit.
def search(+depth: Nat,+k: H.Kit,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,
           +same: E.Linked(a,xs,k),+length: T.Count(a,ys)) ->
  {R.finish(W.limited(H.linked(depth,S.rows(xs),k),input(a,xs,ys,i),m,1n+S.rows(xs))) ==
   L.end(F.run(S.schedule(depth,1n+S.rows(xs)),T.mode(m),F.Owner{},xs,ys,G.At{i},0n)) : W.Flow}:
  +s = S.schedule(depth,1n+S.rows(xs))
  %H.descent(depth,S.rows(xs),k) :
    {R.finish(W.limited(_,input(a,xs,ys,i),m,1n+S.rows(xs))) ==
     L.end(F.run(s,T.mode(m),F.Owner{},xs,ys,G.At{i},0n)) : W.Flow}
  I.induction(s,I.Every{False{}},k,a,xs,m,same,I.schedule(depth,S.rows(xs)))(ys,i,W.BaseLocals{},{==},length)

def frame(+k: H.Kit,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,
          same: E.Linked(a,xs,k),+length: T.Count(a,ys)) ->
  {R.finish(W.limited(H.linked(1n+S.rows(R.initial(a)),S.rows(xs),k),input(a,xs,ys,i),m,1n+S.rows(xs))) ==
   L.end(Z.frame(T.mode(m),xs,ys,i)) : W.Flow}:
  +d : Nat = 1n+S.rows(R.initial(a))
  +f = W.limited(H.linked(d,S.rows(xs),k),input(a,xs,ys,i),m,1n+S.rows(xs))
  T.planned(a,xs,ys,f,+s => L.end(F.run(s,T.mode(m),F.Owner{},xs,ys,G.At{i},0n)),length,
    search(d,k,a,xs,ys,i,m,same,length))

def receive(+body: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+r: W.Flow,
            base: {W.shared(ls) == W.BaseLocals{} : W.Locals},
            ok: {R.finish(W.limited(body,input(a,xs,ys,Z.element(ys,J.key(xs,j))),m,1n+S.rows(xs))) == r : W.Flow}) ->
  A.Returned(body,a,xs,ys,ls,j,m,1n+S.rows(xs),r):
  +id = Z.element(ys,J.key(xs,j))
  +n : Nat = 1n+S.rows(xs)
  %B.owner(a,xs) :
    {R.finish(W.limited(body,R.start(V.params(False{},_,id,W.shared(ls)),ys),m,n)) == r : W.Flow}
  %Equal.sym(W.Locals,W.shared(ls),W.BaseLocals{},base) :
    {R.finish(W.limited(body,R.start(V.params(False{},R.owner(a,xs),id,_),ys),m,n)) == r : W.Flow}
  ok

# Each answer is stated at the exact input of that child. No assumption
# about its numerical result or its effect on any memo field is needed.
def queries(+a: R.ABI,+xs: K.Rows(),+m: Nat,+k: H.Kit,+same: E.Linked(a,xs,k)) ->
  U.Queries(Y.installed(1n+S.rows(R.initial(a)),S.rows(xs),k),a,T.mode(m),xs,m,1n+S.rows(xs)):
  +ls => +j => +base =>
    +index = J.key(xs,j)
    +d : Nat = 1n+S.rows(R.initial(a))
    +rest = H.rest(k)
    (+ys => +len =>
       +id = Z.element(ys,index)
       receive(H.image(k),a,xs,ys,ls,j,m,D.end(F.imaged(T.mode(m),xs,ys,id)),base,
         Q.imaged(a,xs,k,same,ys,id,m,W.BaseLocals{},len)),
     +ys => +len =>
       +id = Z.element(ys,index)
       receive(M.storage(rest),a,xs,ys,ls,j,m,D.end(K.fixed(T.mode(m),xs,ys,id)),base,
         WQ.storage(a,xs,rest,E.is_rest(a,xs,k,same),ys,id,m,W.BaseLocals{},len)),
     +ys => +len =>
       +id = Z.element(ys,index)
       receive(M.region(rest),a,xs,ys,ls,j,m,L.end(F.width(T.mode(m),xs,ys,id)),base,
         E.regions(a,xs,k,same,m)(ys,id,W.BaseLocals{},{==},len)),
     +ys => +len =>
       +id = Z.element(ys,index)
       receive(H.linked(d,S.rows(xs),k),a,xs,ys,ls,j,m,L.end(Z.frame(T.mode(m),xs,ys,id)),base,
         frame(k,a,xs,ys,id,m,same,len)))
