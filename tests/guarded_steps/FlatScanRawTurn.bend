import Base
import ./FlatScanPath.bend as P
import ./FlatScanRawFrame.bend as E
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawQuery.bend as Q
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def moved(+a: R.ABI,+xs: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,
          live: T.Live(ls,P.owner(a,xs),i,j,b,True{})) ->
  T.Live(I.row(a,xs,ls,j),P.owner(a,xs),i,V.next(xs,j),b,True{}):
  (owner,key,_,flag,ok,alias,base) = live
  (owner,key,{==},flag,ok,alias,base)

def pass(+p: W.Slot,+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+zs: K.Rows(),
         live: T.Live(ls,p,i,j,b,True{})) ->
  T.Turn(Q.pass(ls,zs),p,i,Z.More{j,True{},zs}):
  (owner,key,next,_,ok,alias,base) = live
  (W.SetAt{6n,W.Flag{True{}},ls},{==},owner,key,next,{==},ok,alias,base)

def stop(+p: W.Slot,+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+zs: K.Rows(),
         live: T.Live(ls,p,i,j,b,True{})) ->
  T.Turn(Y.stop(ls,zs),p,i,Z.Finished{j,b,False{},zs}):
  (owner,key,next,flag,_,alias,base) = live
  (Y.rejected(ls),{==},owner,key,next,flag,{==},alias,base)

def choose(+inside: Bool,+eq: Bool,+p: W.Slot,+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+zs: K.Rows(),
           live: T.Live(ls,p,i,j,b,True{})) ->
  T.Turn(Bool.pick(W.Flow,inside,Bool.pick(W.Flow,Bool.not(Bool.not(eq)),Q.pass(ls,zs),Y.stop(ls,zs)),W.Trap{}),p,i,
    Bool.pick(Z.Action,inside,Bool.pick(Z.Action,eq,Z.More{j,True{},zs},Z.Finished{j,b,False{},zs}),Z.Fault{})):
  match inside eq:
    case False{} _: {==}
    case True{} True{}: pass(p,ls,i,j,b,zs,live)
    case True{} False{}: stop(p,ls,i,j,b,zs,live)

# The final load tests the original header length. The frame reply
# preserves that length, so the rule can use the current rows directly.
def frame(+a: R.ABI,+xs: K.Rows(),+ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+zs: K.Rows(),+w: Nat,
          live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),len: {S.rows(zs) == S.rows(R.initial(a)) : Nat}) ->
  T.Turn(E.done(a,I.row(a,xs,ls,j),zs,P.element(zs,I.key(xs,j)),w),P.owner(a,xs),i,
    Z.compare(V.next(xs,j),b,zs,I.key(xs,j),w)):
  +p = P.owner(a,xs)
  +e = P.element(zs,I.key(xs,j))
  +l = E.loaded(a,I.row(a,xs,ls,j),e)
  +reply = Bool.pick(W.Flow,E.same(zs,e,w),Q.pass(l,zs),Y.stop(l,zs))
  +plain = Bool.pick(W.Flow,Nat.is_lt(e,S.rows(zs)),reply,W.Trap{})
  %Equal.sym(W.Flow,I.test(e,S.rows(R.initial(a)),reply),plain,I.current(e,S.rows(R.initial(a)),zs,reply,len)) :
    T.Turn(_,p,i,Z.compare(V.next(xs,j),b,zs,I.key(xs,j),w))
  choose(Nat.is_lt(e,S.rows(zs)),Nat.is_eq(w,S.cell(S.row_at(zs,e),7n)),p,l,i,V.next(xs,j),b,zs,
    moved(a,xs,ls,i,j,b,live))
