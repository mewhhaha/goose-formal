import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./SizeClass.bend as D
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./SizeExecution.bend as X
import ./LayoutSchedule.bend as P
import ./ImageCode.bend as B
import ./ImageRule.bend as I
import ./ImageFrame.bend as H
import ./ImageExecution.bend as Y

# A recursive helper starts with private locals. Resume the caller with
# the selected operand and the entire machine state, including the rows
# that were written by the helper or by an earlier call.
def invoke(body: W.Code,p: W.Slot,i: Nat,ys: List<&2,List<&2,Nat>>,+ls: W.Locals,m: Nat) -> W.Flow:
  W.resume(W.exec(body,R.start(K.params(False{},p,i,W.shared(ls)),ys),m),ls)

def size(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +ls: W.Locals,+m: Nat,+depth: Nat,+links: Nat,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(C.linked(depth,links),R.owner(a,xs),i,ys,ls,m)) ==
   R.bind(R.end(D.run(S.schedule(depth,links),S.Modulo{m},xs,ys,D.At{i},D.Class0{})),ls) : W.Flow}:
  +s = S.schedule(depth,links)
  +v = D.run(s,S.Modulo{m},xs,ys,D.At{i},D.Class0{})
  +entry = R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys)
  %C.schedule(depth,links) : {F.path(W.resume(W.exec(_,entry,m),ls)) == R.bind(R.end(v),ls) : W.Flow}
  R.call(W.exec(C.code(s),entry,m),ls,v,
    X.induction(s,True{},a,xs,m,P.schedule(depth,links))(ys,i,False{},W.shared(ls),length))

def image(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ls: W.Locals,+m: Nat,+depth: Nat,+links: Nat,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(B.linked(depth,links),R.owner(a,xs),i,ys,ls,m)) ==
   H.answer(ys,ls,I.run(S.schedule(depth,1n+links),xs,ys,D.At{i})) : W.Flow}:
  +s = S.schedule(depth,1n+links)
  +v = I.run(s,xs,ys,D.At{i})
  +entry = R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys)
  %B.schedule(depth,links) : {F.path(W.resume(W.exec(_,entry,m),ls)) == H.answer(ys,ls,v) : W.Flow}
  H.call(ys,W.exec(B.code(s),entry,m),ls,v,
    Y.induction(s,True{},a,xs,ys,m,length,Y.plan(depth,links))(i,False{},W.shared(ls)))
