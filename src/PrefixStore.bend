import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./MemoFlagStore.bend as Q
import ./MemoRows.bend as M
import ./PrefixCode.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./SizeStores.bend as Store
import ./Wasm.bend as W

# The inlined Boolean setter. It copies the owner, the key and the
# answer to scratch locals, selects the code and writes bits 14 and 15.
def code() -> W.Code:
  A.take(11n,A.after(16n,C.main()),W.End{})

def frame(p: W.Slot,i: Nat,b: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Flag{b},W.SetAt{10n,W.Long{i},W.SetAt{5n,p,ls}}}

def entered(p: W.Slot,i: Nat,b: Bool,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(A.after(10n,code()),R.start(frame(p,i,b,ls),ys),m)

def flagged(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {Store.get(A.after(7n,code()),W.SetAt{10n,W.Long{i},W.SetAt{5n,R.owner(a,xs),ls}},ys,W.Flag{b},m) ==
   entered(R.owner(a,xs),i,b,ls,ys,m) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def load(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},bit: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {W.exec(code(),R.start(ls,ys),m) == entered(R.owner(a,xs),i,b,ls,ys,m) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = entered(p,i,b,ls,ys,m)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {Store.get(A.after(1n,code()),ls,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {Store.get(A.after(3n,code()),W.SetAt{5n,p,ls},ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},bit) :
    {Store.get(A.after(7n,code()),W.SetAt{10n,W.Long{i},W.SetAt{5n,p,ls}},ys,_,m) == goal : W.Flow}
  flagged(b,a,xs,i,ls,ys,m)

def execute(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {L.look(entered(R.owner(a,xs),i,b,ls,ys,m)) ==
   Store.selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
     Q.save(14n,ys,i,b,ls),Q.save(14n,M.reset(ys,i,B.low(32n,i)),i,b,ls)) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+i: Nat,+b: Bool,
             +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +bit: {W.get(ls,3n) == W.Flag{b} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(code(),R.start(ls,ys),m)) == N.goal(R.owner(a,xs),i,N.commit(14n,i,X.Flagged{b,ys})) : L.View}:
  +p = R.owner(a,xs)
  +out = N.goal(p,i,N.commit(14n,i,X.Flagged{b,ys}))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +hit = Q.save(14n,ys,i,b,ls)
  +clear = Q.save(14n,M.reset(ys,i,B.low(32n,i)),i,b,ls)
  %Equal.sym(W.Flow,W.exec(code(),R.start(ls,ys),m),entered(p,i,b,ls,ys,m),load(b,ls,ys,a,xs,i,m,rec,key,bit)) :
    {L.look(_) == out : L.View}
  %Equal.sym(L.View,L.look(entered(p,i,b,ls,ys,m)),Store.selected(Nat.cmp(i,S.rows(R.initial(a))),miss,hit,clear),
    execute(b,a,xs,ys,i,ls,m)) : {_ == out : L.View}
  %count : {Store.selected(Nat.cmp(i,_),miss,hit,clear) == out : L.View}
  Q.branch(14n,Nat.cmp(i,S.rows(ys)),ys,ls,p,i,b,rec,key,bit)
