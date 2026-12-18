import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./CodeSplit.bend as A
import ./ImageFrame.bend as H
import ./ImageExit.bend as E
import ./ImageScan.bend as V

def next(+ys: List<&2,List<&2,Nat>>,tail: W.Code,ls: W.Locals,row: List<&2,Nat>,m: Nat) -> W.Flow:
  W.exec(tail,H.at(ys,ls,R.At{R.wide(row,6n)}),m)

def resume(child: W.Code,tail: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(V.advance(tail),W.leave(W.exec(A.after(28n,V.block(child)),f,m)),m)

def pending(+ys: List<&2,List<&2,Nat>>,child: W.Code,tail: W.Code,+p: W.Slot,j: Nat,ls: W.Locals,+m: Nat,q: W.Slot) -> W.Flow:
  ready = V.ready(ys,p,ls,j)
  W.exec(V.advance(tail),W.leave(W.exec(A.after(16n,V.block(child)),
    W.push(q,ready,W.EmptyStack{},H.state(ys)),m)),m)

def guard(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
          +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat) ->
  {H.done(V.tested(ys,child,tail,H.owner(a,xs,ys),j,ls,m),m) ==
   Bool.pick(W.Flow,Bool.not(D.active(S.row_at(xs,j))),
     H.done(next(ys,tail,V.ready(ys,H.owner(a,xs,ys),ls,j),S.row_at(xs,j),m),m),
     H.done(pending(ys,child,tail,H.owner(a,xs,ys),j,ls,m,W.get(ls,0n)),m)) : W.Flow}:
  {==}

def invoke(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
           +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat) ->
  {H.done(pending(ys,child,tail,H.owner(a,xs,ys),j,ls,m,H.owner(a,xs,ys)),m) ==
   H.done(resume(child,tail,W.resume(W.exec(child,H.start(ys,H.params(False{},H.owner(a,xs,ys),
     R.wide(S.row_at(xs,j),10n),W.shared(ls))),m),V.ready(ys,H.owner(a,xs,ys),ls,j)),m),m) : W.Flow}:
  {==}

def miss(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
         +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat) ->
  {H.done(resume(child,tail,H.answer(ys,V.ready(ys,H.owner(a,xs,ys),ls,j),Some{False{}}),m),m) ==
   H.done(next(ys,tail,V.ready(ys,H.owner(a,xs,ys),ls,j),S.row_at(xs,j),m),m) : W.Flow}:
  {==}

def found(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+child: W.Code,+tail: W.Code,saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(resume(child,tail,H.answer(ys,ls,Some{True{}}),m),m) == H.end(ys,Some{True{}}) : W.Flow}:
  E.hit(ys,ls,m,saved)

def swap(+child: W.Code,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+r: W.Flow,
         same: {F.path(f) == g : W.Flow}, ok: {H.done(resume(child,tail,g,m),m) == r : W.Flow}) ->
  {H.done(resume(child,tail,f,m),m) == r : W.Flow}:
  +post = A.after(28n,V.block(child))
  E.transfer(resume(child,tail,f,m),resume(child,tail,g,m),r,m,
    P.block(V.advance(tail),W.exec(post,f,m),W.exec(post,g,m),m,F.exec(post,f,m,g,same)),ok)
