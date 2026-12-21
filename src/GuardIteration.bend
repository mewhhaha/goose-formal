import Base
import ./GuardRounds.bend as A
import ./GuardScanCode.bend as C
import ./GuardFinish.bend as F
import ./Iteration.bend as E
import ./SizeReturn.bend as R
import ./GuardRule.bend as G
import ./GuardCommit.bend as N
import ./SizeLive.bend as L
import ./Semantics.bend as S
import ./Wasm.bend as W

# The body keeps its original alias depth in local 8. The enclosing
# block consumes the exit, then computes the result in local 3.
def Goal(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+scan: W.Code) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+ls: W.Locals ->
  @owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @cur: {W.get(ls,4n) == W.Full32{j} : W.Slot} ->
  @self: {W.get(ls,5n) == W.Flag{False{}} : W.Slot} ->
  @text: {W.get(ls,6n) == W.Flag{False{}} : W.Slot} ->
  @ok: {W.get(ls,7n) == W.Flag{True{}} : W.Slot} ->
  @alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot} ->
  @len: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {L.look(W.leave(W.limited(scan,R.start(ls,ys),m,1n+S.rows(xs)))) ==
    N.goal(R.owner(a,xs),i,G.answer(ys,G.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}))) : L.View}

def loop(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> Goal(h,xs,i,m,C.scan()):
  +ys => +j => +ls => owner => key => cur => self => text => ok => alias => len =>
    +limit : Nat = 1n+S.rows(xs)
    +f = W.rounds(limit,C.ops(),W.Jump{0n,ls,R.state(ys)},m)
    +rhs = F.result(R.owner(h,xs),i,ys,G.walk(limit,xs,ys,i,S.link(True{},j),False{},False{}))
    %Equal.sym(W.Flow,W.limited(W.End{},f,m,limit),f,E.ended_with(f,m,limit)) :
      {F.finish(limit,m,_) == rhs : L.View}
    A.induction(limit,limit,m,h,xs,ys,i,len)(j,False{},False{},ls,owner,key,cur,self,text,ok,alias)
