import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./GuardStore.bend as Write
import ./MemoFlag.bend as P
import ./MemoFlagStore.bend as Store
import ./GuardRule.bend as G

def goal(p: W.Slot,i: Nat,r: X.Reply) -> L.View:
  P.goal(p,i,r)

def length(a: R.ABI,r: X.Reply) -> Type:
  P.length(a,r)

def commit(i: Nat,r: X.Reply) -> X.Reply:
  P.commit(4n,i,r)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
             +m: Nat,+i: Nat,+b: Bool,
             +r: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +value: {W.get(ls,3n) == W.Flag{b} : W.Slot},
             count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(Write.body(),R.start(ls,ys),m)) == goal(R.owner(a,xs),i,G.write(ys,i,Some{b})) : L.View}:
  Store.simulate(Write.body(),4n,a,xs,ys,ls,m,i,b,r,key,value,Write.execute(b,a,xs,ys,i,ls,m),count)
