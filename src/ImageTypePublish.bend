import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./ImageTypeStore.bend as Write
import ./ImageTypeCommit.bend as N
import ./MemoFlagPublish.bend as P

def end(r: X.Reply) -> W.Flow:
  P.end(r)

def last() -> W.Code:
  A.after(1n,C.raw())

def leave(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(last(),W.leave(f),m)

def tail() -> W.Code:
  A.after(23n,C.main())

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
             ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {R.finish(leave(W.exec(tail(),f,m),m)) == end(N.commit(i,r)) : W.Flow}:
  P.simulate(A.body(Write.body()),2n,a,xs,i,f,m,r,ok,length,
    +ys => +ls => +b => rec => key => v => count => N.simulate(a,xs,ys,ls,m,i,b,rec,key,v,count))
