import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./ImageTypeStore.bend as Write
import ./SizeStores.bend as Store

def goal(p: W.Slot,i: Nat,r: X.Reply) -> L.View:
  match r:
    case X.Failed{}: L.SizeStop{}
    case X.Flagged{b,ys}: L.LiveSize{p,W.Long{i},W.Flag{b},R.state(ys)}

def commit(i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{b,ys}: X.write(ys,i,Some{b})

def length(a: R.ABI,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{_,ys}: {S.rows(ys) == S.rows(R.initial(a)) : Nat}

def branch(+order: Cmp,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,+p: W.Slot,+i: Nat,+b: Bool,
           rec: {W.get(ls,0n) == p : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           value: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {Store.selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
       Write.save(ys,i,b,ls),Write.save(M.reset(ys,i,B.low(32n,i)),i,b,ls)) ==
   goal(p,i,Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,X.changed(ys,i,b)},X.Failed{})) : L.View}:
  match order:
    case LT{}:
      +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
      +zs = M.reset(ys,i,B.low(32n,i))
      +out = R.state(X.changed(ys,i,b))
      +lhs = Store.selected(LT{},miss,Write.save(ys,i,b,ls),Write.save(zs,i,b,ls))
      %rec : {lhs == L.LiveSize{_,W.Long{i},W.Flag{b},out} : L.View}
      %key : {lhs == L.LiveSize{W.get(ls,0n),_,W.Flag{b},out} : L.View}
      %value : {lhs == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,out} : L.View}
      Write.put(b,miss,ys,zs,ls,i)
    case EQ{}: {==}
    case GT{}: {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
             +m: Nat,+i: Nat,+b: Bool,
             +r: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +value: {W.get(ls,3n) == W.Flag{b} : W.Slot},
             count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(Write.body(),R.start(ls,ys),m)) == goal(R.owner(a,xs),i,X.write(ys,i,Some{b})) : L.View}:
  +p = R.owner(a,xs)
  +rhs = goal(p,i,X.write(ys,i,Some{b}))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +hit = Write.save(ys,i,b,ls)
  +clear = Write.save(M.reset(ys,i,B.low(32n,i)),i,b,ls)
  +v = Write.stage(b,ls,ys,m)
  +w = Write.advance(b,ls,ys,p,i,m)
  %Equal.sym(L.View,L.look(W.exec(Write.body(),R.start(ls,ys),m)),L.look(v),Write.by_flag(ls,ys,m,b,value)) :
    {_ == rhs : L.View}
  %Equal.sym(W.Flow,v,w,Write.load(b,ls,ys,a,xs,i,m,r,key)) :
    {L.look(_) == rhs : L.View}
  %Equal.sym(L.View,L.look(w),Store.selected(Nat.cmp(i,S.rows(R.initial(a))),miss,hit,clear),
      Write.execute(b,a,xs,ys,i,ls,m)) : {_ == rhs : L.View}
  %count : {Store.selected(Nat.cmp(i,_),miss,hit,clear) == rhs : L.View}
  branch(Nat.cmp(i,S.rows(ys)),ys,ls,p,i,b,r,key,value)
