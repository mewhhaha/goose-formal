import Base
import ./SizeExit.bend as Exit
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./ImageFrame.bend as Y
import ./CallPath.bend as P
import ./ImageTypeCommit.bend as N
import ./ImageTypePublish.bend as Pub

# A pending result still has the update in front of it. It records
# both the table that is live now and the exact answer after writing.
def Pending(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,v: L.View,out: X.Reply) -> Type:
  (&r:X.Reply -> ({v == N.goal(R.owner(a,xs),i,r) : L.View} &
    N.length(a,r) & {N.commit(i,r) == out : X.Reply}))

def chosen(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: L.View,+out: X.Reply,+u: L.View,
           same: {v == u : L.View},ok: Pending(a,xs,i,u,out)) ->
  Pending(a,xs,i,v,out):
  %Equal.sym(L.View,v,u,same) : Pending(a,xs,i,_,out)
  ok

def emit(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+out: X.Reply,
         ok: Pending(a,xs,i,L.look(f),out)) ->
  {R.finish(Pub.leave(W.exec(Pub.tail(),f,m),m)) == Pub.end(out) : W.Flow}:
  (+r,live,count,same) = ok
  %same : {R.finish(Pub.leave(W.exec(Pub.tail(),f,m),m)) == Pub.end(_) : W.Flow}
  Pub.simulate(a,xs,i,f,m,r,live,count)

def result(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ls: W.Locals,+out: Maybe<&2,Bool>,+m: Nat,
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Pending(a,xs,i,L.look(W.leave(W.exec(A.after(7n,C.decision()),W.leave(Y.answer(ys,ls,out)),m))),X.write(ys,i,out)):
  match out:
    case None{}: (X.Failed{},{==},Unit{},{==})
    case Some{+b}:
      +v : L.View = L.LiveSize{W.get(ls,0n),W.get(ls,1n),W.Flag{b},R.state(ys)}
      (X.Flagged{b,ys},
        (%rec : {v == L.LiveSize{_,W.Long{i},W.Flag{b},R.state(ys)} : L.View}
         %key : {v == L.LiveSize{W.get(ls,0n),_,W.Flag{b},R.state(ys)} : L.View}
         {==}),count,{==})

def post(f: W.Flow,m: Nat) -> W.Flow:
  W.leave(W.exec(A.after(7n,C.decision()),W.leave(f),m))

def view(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {L.look(f) == L.look(g) : L.View}:
  L.use(f,g,L.look(g),ok,{==})

def leave(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,same: {F.path(f) == g : W.Flow}) ->
  {L.look(W.leave(W.exec(code,W.leave(f),m))) == L.look(W.leave(W.exec(code,W.leave(g),m))) : L.View}:
  +x = W.exec(code,W.leave(f),m)
  +y = W.exec(code,W.leave(g),m)
  view(W.leave(x),W.leave(y),Exit.step(x,y,P.continue(code,W.leave(f),W.leave(g),m,F.leave(f,g,same))))
