import Base
import ./Bits.bend as B
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardScanLimit.bend as Q
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./MemoFlag.bend as N
import ./MemoFlagPublish.bend as P
import ./MemoFlagStore.bend as H
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./SizeStores.bend as Y
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

# The flat caller loads receiver, key and Boolean into locals 5, 11
# and 6. The inlined helper chooses a code in local 4, then performs
# one guarded two-bit update. Keep the final three instructions apart.
def tail() -> W.Code:
  A.after(16n,A.body(T.code()))

def store() -> W.Code:
  A.take(11n,tail(),W.End{})

def advance(ys: K.Rows(),ls: W.Locals,p: W.Slot,i: Nat,b: Bool,m: Nat) -> W.Flow:
  +base : W.Locals = W.SetAt{11n,W.Long{i},W.SetAt{5n,p,ls}}
  Y.get(A.after(7n,store()),base,ys,W.Flag{b},m)

def load(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat,+b: Bool,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         flag: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {W.exec(store(),R.start(ls,ys),m) == advance(ys,ls,R.owner(a,xs),i,b,m) : W.Flow}:
  +p = R.owner(a,xs)
  +base : W.Locals = W.SetAt{5n,p,ls}
  +end = advance(ys,ls,p,i,b,m)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Y.get(A.after(1n,store()),ls,ys,_,m) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Y.get(A.after(3n,store()),base,ys,_,m) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},flag) :
    {Y.get(A.after(7n,store()),W.SetAt{11n,W.Long{i},base},ys,_,m) == end : W.Flow}
  {==}

# Follow both selected code branches and both tag outcomes. A mismatched
# tag resets the old word before the final mask and OR at shift 6.
def execute(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat,+b: Bool) ->
  {L.look(advance(ys,ls,R.owner(a,xs),i,b,m)) ==
    Y.selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
      H.save(6n,ys,i,b,ls),H.save(6n,M.reset(ys,i,B.low(32n,i)),i,b,ls)) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def simulate(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat,+b: Bool,
             +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +flag: {W.get(ls,3n) == W.Flag{b} : W.Slot},
             count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(store(),R.start(ls,ys),m)) ==
   N.goal(R.owner(a,xs),i,N.commit(6n,i,X.Flagged{b,ys})) : L.View}:
  +p = R.owner(a,xs)
  +out = N.goal(p,i,N.commit(6n,i,X.Flagged{b,ys}))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +hit = H.save(6n,ys,i,b,ls)
  +clear = H.save(6n,M.reset(ys,i,B.low(32n,i)),i,b,ls)
  +next = advance(ys,ls,p,i,b,m)
  %Equal.sym(W.Flow,W.exec(store(),R.start(ls,ys),m),next,load(a,xs,ys,ls,m,i,b,rec,key,flag)) :
    {L.look(_) == out : L.View}
  %Equal.sym(L.View,L.look(next),Y.selected(Nat.cmp(i,S.rows(R.initial(a))),miss,hit,clear),
      execute(a,xs,ys,ls,m,i,b)) : {_ == out : L.View}
  %count : {Y.selected(Nat.cmp(i,_),miss,hit,clear) == out : L.View}
  H.branch(6n,Nat.cmp(i,S.rows(ys)),ys,ls,p,i,b,rec,key,flag)

def publish(+a: R.ABI,+xs: K.Rows(),+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
            ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {R.finish(P.leave(W.exec(tail(),f,m),m)) == P.end(N.commit(6n,i,r)) : W.Flow}:
  +v = W.exec(store(),f,m)
  +out = N.commit(6n,i,r)
  %Equal.sym(W.Flow,W.exec(tail(),f,m),W.exec(P.ret(),v,m),J.compose(J.prefix(store()),P.ret(),f,m)) :
    {R.finish(P.leave(_,m)) == P.end(out) : W.Flow}
  P.emit(R.owner(a,xs),i,v,m,out,P.write(store(),6n,a,xs,i,f,m,r,ok,length,
    +ys => +ls => +b => rec => key => flag => count => simulate(a,xs,ys,ls,m,i,b,rec,key,flag,count)))

def leave(+a: R.ABI,+xs: K.Rows(),+i: Nat,+f: W.Flow,+m: Nat,+n: Nat,+r: X.Reply,
          ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {R.finish(W.limited(P.last(),W.leave(W.limited(tail(),f,m,n)),m,n)) == P.end(N.commit(6n,i,r)) : W.Flow}:
  +t = W.limited(tail(),f,m,n)
  +out = P.end(N.commit(6n,i,r))
  %Equal.sym(W.Flow,W.limited(P.last(),W.leave(t),m,n),P.leave(t,m),Q.same(P.last(),W.leave(t),m,n,{==})) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Flow,t,W.exec(tail(),f,m),Q.same(tail(),f,m,n,{==})) :
    {R.finish(P.leave(_,m)) == out : W.Flow}
  publish(a,xs,i,f,m,r,ok,length)
