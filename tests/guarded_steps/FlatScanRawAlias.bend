import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawMove.bend as J
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def resume(+c: W.Code,+ls: W.Locals,+ys: K.Rows(),+m: Nat,+n: Nat,alias: W.Slot) -> W.Flow:
  +body = A.after(16n,A.block(47n,c))
  +f = W.limited(body,W.push(alias,ls,W.EmptyStack{},R.state(ys)),m,n)
  F.path(W.leave(f))

def selected(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
             +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat) ->
  {F.path(W.limited(A.take(1n,A.after(47n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(J.moved(a,xs,ls,j),ys),m,n)) ==
   Bool.pick(W.Flow,D.active(P.row(xs,j)),R.start(J.moved(a,xs,ls,j),ys),
     resume(Q.ops(im,fx,wd,fr),J.moved(a,xs,ls,j),ys,m,n,W.get(ls,8n))) : W.Flow}:
  {==}

# Padding restores the saved alias flag and immediately repeats.
def padding(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
            +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat,alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.limited(A.take(1n,A.after(47n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(J.moved(a,xs,ls,j),ys),m,n)) ==
   Bool.pick(W.Flow,D.active(P.row(xs,j)),R.start(J.moved(a,xs,ls,j),ys),
     W.Jump{0n,J.moved(a,xs,ls,j),R.state(ys)}) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +l = J.moved(a,xs,ls,j)
  +f = F.path(W.limited(A.take(1n,A.after(47n,c),W.End{}),R.start(l,ys),m,n))
  %alias : {f == Bool.pick(W.Flow,D.active(P.row(xs,j)),R.start(l,ys),resume(c,l,ys,m,n,_)) : W.Flow}
  selected(im,fx,wd,fr,a,xs,ys,ls,m,n,j)
