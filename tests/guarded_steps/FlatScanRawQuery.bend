import Base
import ./CodeSplit.bend as A
import ./FlatScanFlow.bend as C
import ./FlatScanPath.bend as P
import ./FlatScanRawFlow.bend as F
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanTarget.bend as Q
import ./SizeProbe.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# Each of the four calls loads the receiver again from slot zero and
# the element index from the current type row. The original owner
# continues to point to the immutable table headers.
def read(ctx: C.Context,c: W.Code,ls: W.Locals,ys: K.Rows(),+m: Nat,+n: Nat,p: W.Slot) -> W.Flow:
  +input = W.push(p,ls,W.EmptyStack{},R.state(ys))
  F.see(ctx,W.limited(A.after(1n,c),input,m,n),m,n)

def child(body: W.Code,p: W.Slot,+ys: K.Rows(),k: Nat,ls: W.Locals,m: Nat,n: Nat) -> W.Flow:
  W.limited(body,R.start(D.params(False{},p,P.element(ys,k),W.shared(ls)),ys),m,n)

def call(ctx: C.Context,body: W.Code,+a: R.ABI,+xs: K.Rows(),ys: K.Rows(),
         +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat) -> W.Flow:
  +f = child(body,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)
  F.see(ctx,W.resume(f,I.row(a,xs,ls,j)),m,n)

def start(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot}) ->
  {Y.active(Q.ops(im,fx,wd,fr),I.row(a,xs,ls,j),ys,m,n) ==
   call(P.after_image(Q.ops(im,fx,wd,fr)),im,a,xs,ys,ls,j,m,n) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  %Equal.sym(W.Slot,W.get(ls,0n),P.owner(a,xs),owner) :
    {read(P.common(c),P.image_test(c),I.row(a,xs,ls,j),ys,m,n,_) ==
     call(P.after_image(c),im,a,xs,ys,ls,j,m,n) : W.Flow}
  {==}

def pass(ls: W.Locals,zs: K.Rows()) -> W.Flow:
  W.Jump{0n,W.SetAt{6n,W.Flag{True{}},ls},R.state(zs)}

def image(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,+v: Bool,+zs: K.Rows(),
          owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
          ok: {R.finish(child(im,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)) == C.result(W.Flag{v},zs) : W.Flow}) ->
  {call(P.after_image(Q.ops(im,fx,wd,fr)),im,a,xs,ys,ls,j,m,n) ==
   Bool.pick(W.Flow,Bool.not(v),call(P.after_fixed(Q.ops(im,fx,wd,fr)),fx,a,xs,zs,ls,j,m,n),
     pass(I.row(a,xs,ls,j),zs)) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  %owner :
    {call(P.after_image(c),im,a,xs,ys,ls,j,m,n) ==
     Bool.pick(W.Flow,Bool.not(v),read(P.finish(c),P.fixed_test(c),r,zs,m,n,_),pass(r,zs)) : W.Flow}
  F.use(P.after_image(c),child(im,P.owner(a,xs),ys,I.key(xs,j),ls,m,n),r,m,n,W.Flag{v},zs,ok)
