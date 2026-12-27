import Base
import ./CodeSplit.bend as A
import ./FlatScanFlow.bend as C
import ./FlatScanPath.bend as P
import ./FlatScanRawFlow.bend as F
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawQuery.bend as Q
import ./FlatScanRawRegion.bend as G
import ./FlatScanRawTable.bend as H
import ./FlatScanTarget.bend as T
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def frame(c: W.Code) -> W.Code:
  P.no(A.after(14n,P.fixed_test(c)))

def current(+c: W.Code,ls: W.Locals,zs: K.Rows(),+m: Nat,+n: Nat,w: Nat,p: W.Slot) -> W.Flow:
  +input = W.push(p,ls,R.value(w),R.state(zs))
  F.see(C.FlatClose{P.finish(c)},W.limited(A.after(13n,frame(c)),input,m,n),m,n)

def loaded(a: R.ABI,ls: W.Locals,e: Nat) -> W.Locals:
  W.SetAt{12n,W.Long{e},H.frame(a,ls)}

def same(+zs: K.Rows(),e: Nat,w: Nat) -> Bool:
  Bool.not(Nat.is_ne(w,S.cell(S.row_at(zs,e),7n)))

def done(+a: R.ABI,ls: W.Locals,+zs: K.Rows(),+e: Nat,w: Nat) -> W.Flow:
  +live = loaded(a,ls,e)
  I.test(e,S.rows(R.initial(a)),Bool.pick(W.Flow,same(zs,e,w),Q.pass(live,zs),Y.stop(live,zs)))

# Reload the receiver and the element after the frame call. Both
# the index and the width must be read from its returned type rows.
def compared(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+zs: K.Rows(),
             +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,+w: Nat,
             alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  {current(T.ops(im,fx,wd,fr),I.row(a,xs,ls,j),zs,m,n,w,P.owner(a,xs)) ==
   done(a,I.row(a,xs,ls,j),zs,P.element(zs,I.key(xs,j)),w) : W.Flow}:
  +c = T.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  +e = P.element(zs,I.key(xs,j))
  +l = loaded(a,r,e)
  %alias : {current(c,r,zs,m,n,w,P.owner(a,xs)) ==
    I.test(e,S.rows(R.initial(a)),Bool.pick(W.Flow,same(zs,e,w),Q.pass(l,zs),G.fail(c,l,zs,m,n,_))) : W.Flow}
  {==}

def measured(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
             +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,+w: Nat,+zs: K.Rows(),
             owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
             alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},
             ok: {R.finish(Q.child(fr,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)) == C.result(W.Long{w},zs) : W.Flow}) ->
  {Q.call(P.after_frame(T.ops(im,fx,wd,fr)),fr,a,xs,ys,ls,j,m,n) ==
   done(a,I.row(a,xs,ls,j),zs,P.element(zs,I.key(xs,j)),w) : W.Flow}:
  +c = T.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  +left = Q.call(P.after_frame(c),fr,a,xs,ys,ls,j,m,n)
  %compared(im,fx,wd,fr,a,xs,zs,ls,j,m,n,w,alias) : {left == _ : W.Flow}
  %owner : {left == current(c,r,zs,m,n,w,_) : W.Flow}
  F.use(P.after_frame(c),Q.child(fr,P.owner(a,xs),ys,I.key(xs,j),ls,m,n),r,m,n,W.Long{w},zs,ok)
