import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as P
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./MemoInsert.bend as Insert
import ./SizeStores.bend as Store
import ./TwoBits.bend as Bits

# The two branches may allocate different scratch locals. Keep their
# actual instructions after the receiver/key loads. Each call site must
# reconstruct the complete setter and prove both arms' actual writes.
def arm(c: W.Code,b: Bool) -> W.Code:
  match b:
    case True{}: A.after(6n,A.body(A.body(c)))
    case False{}: A.after(4n,A.body(c))

def half(c: W.Code,b: Bool) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Set{4n},W.Step{W.Get{1n},arm(c,b)}}}

def outer(+c: W.Code) -> W.Code:
  W.Block{W.Step{W.Get{3n},W.Step{W.Eqz32{},W.Step{W.BrIf{0n},half(c,True{})}}},half(c,False{})}

def body(c: W.Code) -> W.Code:
  W.Block{outer(c),W.End{}}

def finish(c: W.Code,b: Bool,f: W.Flow,m: Nat) -> W.Flow:
  match b:
    case True{}: W.leave(W.exec(half(c,False{}),W.leave(f),m))
    case False{}: W.leave(f)

def advance(+c: W.Code,+b: Bool,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,i: Nat,+m: Nat) -> W.Flow:
  frame : W.Locals = W.SetAt{4n,p,ls}
  finish(c,b,Store.get(arm(c,b),frame,ys,W.Long{i},m),m)

def save(+n: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,ls: W.Locals) -> L.View:
  bits = Bits.mix(32n,M.bits(ys,i),Bits.place(32n,B.low(5n,n),3n),Bits.place(32n,B.low(5n,n),X.code(b)))
  L.live(ls,R.state(S.replaced(ys,i,25n,B.value(bits))))

def Writes(c: W.Code,+n: Nat,+b: Bool,+a: R.ABI,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+ls: W.Locals,m: Nat) -> Type:
  {L.look(advance(c,b,ls,ys,R.owner(a,xs),i,m)) ==
    Store.selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
      save(n,ys,i,b,ls),save(n,M.reset(ys,i,B.low(32n,i)),i,b,ls)) : L.View}

def assign(+n: Nat,+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals) ->
  {save(n,ys,i,b,ls) == L.live(ls,R.state(Insert.replace(ys,i,n,X.code(b)))) : L.View}:
  %Bits.insert(32n,B.low(5n,n),M.bits(ys,i),X.code(b)) :
    {save(n,ys,i,b,ls) == L.live(ls,R.state(S.replaced(ys,i,25n,B.value(_)))) : L.View}
  {==}

def put(+n: Nat,+b: Bool,+reset: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>, +ls: W.Locals,+i: Nat) ->
  {Store.selected(LT{},reset,save(n,ys,i,b,ls),save(n,zs,i,b,ls)) ==
   L.live(ls,R.state(Insert.replace(Bool.pick(List<&2,List<&2,Nat>>,reset,zs,ys),i,n,X.code(b)))) : L.View}:
  match reset:
    case True{}: assign(n,b,zs,i,ls)
    case False{}: assign(n,b,ys,i,ls)

def stage(+c: W.Code,+b: Bool,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  +m = m
  finish(c,b,W.exec(half(c,b),R.start(ls,ys),m),m)

def load(+c: W.Code,+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {stage(c,b,ls,ys,m) == advance(c,b,ls,ys,R.owner(a,xs),i,m) : W.Flow}:
  match b:
    case True{}:
      +p = R.owner(a,xs)
      +goal = advance(c,True{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(c,True{},Store.get(A.after(1n,half(c,True{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(c,True{},Store.get(A.after(3n,half(c,True{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}
    case False{}:
      +p = R.owner(a,xs)
      +goal = advance(c,False{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(c,False{},Store.get(A.after(1n,half(c,False{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(c,False{},Store.get(A.after(3n,half(c,False{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}

def selected(+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> W.Flow:
  +f = Store.get(A.after(1n,A.body(outer(c))),ls,ys,v,m)
  W.leave(W.exec(half(c,False{}),W.leave(f),m))

def bit(+c: W.Code,+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {L.look(selected(c,ls,ys,m,W.Flag{b})) == L.look(stage(c,b,ls,ys,m)) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def by_flag(+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+b: Bool,
            flag: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {L.look(W.exec(body(c),R.start(ls,ys),m)) == L.look(stage(c,b,ls,ys,m)) : L.View}:
  +goal = L.look(stage(c,b,ls,ys,m))
  +entry = selected(c,ls,ys,m,W.get(ls,3n))
  %Equal.sym(W.Flow,W.exec(W.End{},entry,m),entry,F.end_in(entry,m,W.scratch())) :
    {L.look(_) == goal : L.View}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},flag) :
    {L.look(selected(c,ls,ys,m,_)) == goal : L.View}
  bit(c,b,ls,ys,m)

def branch(+n: Nat,+order: Cmp,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,+p: W.Slot,+i: Nat,+b: Bool,
           rec: {W.get(ls,0n) == p : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           value: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {Store.selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
       save(n,ys,i,b,ls),save(n,M.reset(ys,i,B.low(32n,i)),i,b,ls)) ==
   P.goal(p,i,Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,P.changed(n,ys,i,b)},X.Failed{})) : L.View}:
  match order:
    case LT{}:
      +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
      +zs = M.reset(ys,i,B.low(32n,i))
      +out = R.state(P.changed(n,ys,i,b))
      +lhs = Store.selected(LT{},miss,save(n,ys,i,b,ls),save(n,zs,i,b,ls))
      %rec : {lhs == L.LiveSize{_,W.Long{i},W.Flag{b},out} : L.View}
      %key : {lhs == L.LiveSize{W.get(ls,0n),_,W.Flag{b},out} : L.View}
      %value : {lhs == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,out} : L.View}
      put(n,b,miss,ys,zs,ls,i)
    case EQ{}: {==}
    case GT{}: {==}

def simulate(+c: W.Code,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
             +m: Nat,+i: Nat,+b: Bool,
             +r: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +value: {W.get(ls,3n) == W.Flag{b} : W.Slot},
             writes: Writes(c,n,b,a,xs,ys,i,ls,m),count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(body(c),R.start(ls,ys),m)) == P.goal(R.owner(a,xs),i,P.commit(n,i,X.Flagged{b,ys})) : L.View}:
  +p = R.owner(a,xs)
  +rhs = P.goal(p,i,P.commit(n,i,X.Flagged{b,ys}))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +hit = save(n,ys,i,b,ls)
  +clear = save(n,M.reset(ys,i,B.low(32n,i)),i,b,ls)
  +v = stage(c,b,ls,ys,m)
  +w = advance(c,b,ls,ys,p,i,m)
  %Equal.sym(L.View,L.look(W.exec(body(c),R.start(ls,ys),m)),L.look(v),by_flag(c,ls,ys,m,b,value)) :
    {_ == rhs : L.View}
  %Equal.sym(W.Flow,v,w,load(c,b,ls,ys,a,xs,i,m,r,key)) :
    {L.look(_) == rhs : L.View}
  %Equal.sym(L.View,L.look(w),Store.selected(Nat.cmp(i,S.rows(R.initial(a))),miss,hit,clear),
      writes) : {_ == rhs : L.View}
  %count : {Store.selected(Nat.cmp(i,_),miss,hit,clear) == rhs : L.View}
  branch(n,Nat.cmp(i,S.rows(ys)),ys,ls,p,i,b,r,key,value)
