import Base
import ./CodeSplit.bend as A
import ./FlatScanFlow.bend as C
import ./FlatScanPath.bend as P
import ./FlatScanRawFlow.bend as F
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawQuery.bend as Q
import ./FlatScanTarget.bend as T
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def fail(+c: W.Code,ls: W.Locals,ys: K.Rows(),+m: Nat,+n: Nat,x: W.Slot) -> W.Flow:
  +stack = W.push(x,Y.rejected(ls),W.EmptyStack{},R.state(ys))
  F.see(P.common(c),W.limited(A.after(21n,P.image_test(c)),stack,m,n),m,n)

def width_ready(+c: W.Code) -> C.Context:
  C.FlatClose{C.FlatNext{A.after(14n,P.fixed_test(c)),P.finish(c)}}

def fixed(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,+v: Bool,+zs: K.Rows(),
          owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},
          ok: {R.finish(Q.child(fx,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)) == C.result(W.Flag{v},zs) : W.Flow}) ->
  {Q.call(P.after_fixed(T.ops(im,fx,wd,fr)),fx,a,xs,ys,ls,j,m,n) ==
   Bool.pick(W.Flow,Bool.not(v),Y.stop(I.row(a,xs,ls,j),zs),
     Q.call(P.after_width(T.ops(im,fx,wd,fr)),wd,a,xs,zs,ls,j,m,n)) : W.Flow}:
  +c = T.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  +left = Q.call(P.after_fixed(c),fx,a,xs,ys,ls,j,m,n)
  %alias : {left == Bool.pick(W.Flow,Bool.not(v),fail(c,r,zs,m,n,_),
      Q.call(P.after_width(c),wd,a,xs,zs,ls,j,m,n)) : W.Flow}
  %owner : {left == Bool.pick(W.Flow,Bool.not(v),fail(c,r,zs,m,n,W.get(ls,8n)),
      Q.read(width_ready(c),P.no(A.after(13n,P.fixed_test(c))),r,zs,m,n,_)) : W.Flow}
  F.use(P.after_fixed(c),Q.child(fx,P.owner(a,xs),ys,I.key(xs,j),ls,m,n),r,m,n,W.Flag{v},zs,ok)

def width(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,+v: Nat,+zs: K.Rows(),
          owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},
          ok: {R.finish(Q.child(wd,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)) == C.result(W.Long{v},zs) : W.Flow}) ->
  {Q.call(P.after_width(T.ops(im,fx,wd,fr)),wd,a,xs,ys,ls,j,m,n) ==
   Bool.pick(W.Flow,Nat.is_ne(v,0n),Y.stop(I.row(a,xs,ls,j),zs),
     Q.call(P.after_frame(T.ops(im,fx,wd,fr)),fr,a,xs,zs,ls,j,m,n)) : W.Flow}:
  +c = T.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  +left = Q.call(P.after_width(c),wd,a,xs,ys,ls,j,m,n)
  %alias : {left == Bool.pick(W.Flow,Nat.is_ne(v,0n),fail(c,r,zs,m,n,_),
      Q.call(P.after_frame(c),fr,a,xs,zs,ls,j,m,n)) : W.Flow}
  %owner : {left == Bool.pick(W.Flow,Nat.is_ne(v,0n),fail(c,r,zs,m,n,W.get(ls,8n)),
      Q.read(C.FlatClose{P.finish(c)},P.no(A.after(14n,P.fixed_test(c))),r,zs,m,n,_)) : W.Flow}
  F.use(P.after_width(c),Q.child(wd,P.owner(a,xs),ys,I.key(xs,j),ls,m,n),r,m,n,W.Long{v},zs,ok)
