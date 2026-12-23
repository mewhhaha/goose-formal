import Base
import ./CallPath.bend as P
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./MemoFlagPublish.bend as Pub
import ./PrefixCode.bend as C
import ./PrefixStore.bend as Store
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# Everything after the scan block: the setter, then the return of the
# same answer through local 2.
def tail() -> W.Code:
  A.after(16n,C.main())

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
             ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {R.finish(Pub.leave(W.exec(tail(),f,m),m)) == Pub.end(N.commit(14n,i,r)) : W.Flow}:
  +g = W.exec(Store.code(),f,m)
  %Equal.sym(W.Flow,W.exec(tail(),f,m),W.exec(Pub.ret(),g,m),J.compose(J.prefix(Store.code()),Pub.ret(),f,m)) :
    {R.finish(Pub.leave(_,m)) == Pub.end(N.commit(14n,i,r)) : W.Flow}
  Pub.emit(R.owner(a,xs),i,g,m,N.commit(14n,i,r),
    Pub.write(Store.code(),14n,a,xs,i,f,m,r,ok,length,
      +ys => +ls => +b => rec => key => bit => count => Store.simulate(a,xs,ys,ls,m,i,b,rec,key,bit,count)))
