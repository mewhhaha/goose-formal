import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawSplit.bend as L
import ./FlatScanTarget.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def rejected(ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Flag{False{}},ls}

def stop(ls: W.Locals,ys: K.Rows()) -> W.Flow:
  W.Jump{1n,rejected(ls),R.state(ys)}

def restore(+c: W.Code,ls: W.Locals,ys: K.Rows(),+m: Nat,+n: Nat,x: W.Slot) -> W.Flow:
  +other = A.block(1n,P.decision(c))
  +stack = W.push(x,rejected(ls),W.EmptyStack{},R.state(ys))
  +done = W.limited(A.after(27n,other),stack,m,n)
  L.run(A.after(91n,c),W.leave(W.leave(done)),m,n)

def active(+c: W.Code,ls: W.Locals,ys: K.Rows(),+m: Nat,+n: Nat) -> W.Flow:
  +frame = W.limited(A.after(37n,P.reference(c)),R.start(ls,ys),m,n)
  +fallback = W.limited(A.after(1n,P.decision(c)),W.leave(frame),m,n)
  L.run(A.after(91n,c),W.leave(fallback),m,n)

def choose(+t: List<&2,Nat>,+keep: W.Flow,fail: W.Flow,go: W.Flow) -> W.Flow:
  +other = Bool.pick(W.Flow,Nat.is_eq(S.cell(t,0n),3n),keep,Bool.pick(W.Flow,Nat.is_eq(S.cell(t,0n),2n),keep,fail))
  Bool.pick(W.Flow,Nat.is_ne(S.cell(t,0n),7n),other,
    Bool.pick(W.Flow,Cmp.is_lt(Z.compare(S.cell(t,11n),0n)),other,
    Bool.pick(W.Flow,Cmp.is_lt(Z.compare(S.cell(t,13n),0n)),other,go)))

def reply(+c: W.Code,+ls: W.Locals,+ys: K.Rows(),k: Nat,+m: Nat,+n: Nat,x: W.Slot) -> W.Flow:
  choose(S.row_at(ys,k),W.Jump{0n,ls,R.state(ys)},restore(c,ls,ys,m,n,x),active(c,ls,ys,m,n))

# The tests run on the current rows through the saved type pointer.
# Leave the reference arm suspended until it is actually selected.
def actual(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
           +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat) ->
  {L.run(A.after(90n,Q.ops(im,fx,wd,fr)),R.start(I.row(a,xs,ls,j),ys),m,n) ==
   reply(Q.ops(im,fx,wd,fr),I.row(a,xs,ls,j),ys,I.key(xs,j),m,n,W.get(ls,8n)) : W.Flow}:
  {==}

def seen(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
         +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat,alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  {L.run(A.after(90n,Q.ops(im,fx,wd,fr)),R.start(I.row(a,xs,ls,j),ys),m,n) ==
   choose(S.row_at(ys,I.key(xs,j)),W.Jump{0n,I.row(a,xs,ls,j),R.state(ys)},
     stop(I.row(a,xs,ls,j),ys),active(Q.ops(im,fx,wd,fr),I.row(a,xs,ls,j),ys,m,n)) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +r = I.row(a,xs,ls,j)
  %alias : {L.run(A.after(90n,c),R.start(r,ys),m,n) == reply(c,r,ys,I.key(xs,j),m,n,_) : W.Flow}
  actual(im,fx,wd,fr,a,xs,ys,ls,m,n,j)
