import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./MemoInsert.bend as Insert
import ./SizeStores.bend as Store
import ./TwoBits.bend as Bits

# Both values flow through an inlined setter. For true the setter
# exits through two labels. The false branch only leaves the last one.
def body() -> W.Code:
  A.take(1n,A.after(23n,C.main()),W.End{})

def outer() -> W.Code:
  A.body(body())

def half(b: Bool) -> W.Code:
  match b:
    case True{}: A.after(3n,A.body(outer()))
    case False{}: A.after(1n,outer())

def finish(b: Bool,f: W.Flow,m: Nat) -> W.Flow:
  match b:
    case True{}: W.leave(W.exec(half(False{}),W.leave(f),m))
    case False{}: W.leave(f)

def advance(+b: Bool,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,i: Nat,+m: Nat) -> W.Flow:
  frame : W.Locals = W.SetAt{4n,p,ls}
  finish(b,Store.get(A.after(3n,half(b)),frame,ys,W.Long{i},m),m)

def save(+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,ls: W.Locals) -> L.View:
  keep = B.truncate(32n,B.expand(W.negative32([],51n),32n))
  low = B.intersect(B.digits(32n,M.bits(ys,i)),keep)
  hi = B.digits(32n,Bool.pick(Nat,b,8n,4n))
  bits = B.value(B.union(B.truncate(32n,low),hi))
  L.live(ls,R.state(S.replaced(ys,i,25n,bits)))

def execute(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat) ->
  {L.look(advance(b,ls,ys,R.owner(a,xs),i,m)) ==
    Store.selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
      save(ys,i,b,ls),save(M.reset(ys,i,B.low(32n,i)),i,b,ls)) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def inserted(+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals) ->
  {save(ys,i,b,ls) ==
    L.live(ls,R.state(S.replaced(ys,i,25n,B.value(Bits.mix(32n,M.bits(ys,i),Bits.place(32n,2n,3n),Bits.place(32n,2n,X.code(b))))))) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def assign(+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals) ->
  {save(ys,i,b,ls) == L.live(ls,R.state(Insert.replace(ys,i,2n,X.code(b)))) : L.View}:
  %Bits.insert(32n,2n,M.bits(ys,i),X.code(b)) :
    {save(ys,i,b,ls) == L.live(ls,R.state(S.replaced(ys,i,25n,B.value(_)))) : L.View}
  inserted(b,ys,i,ls)

def put(+b: Bool,+reset: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>, +ls: W.Locals,+i: Nat) ->
  {Store.selected(LT{},reset,save(ys,i,b,ls),save(zs,i,b,ls)) ==
   L.live(ls,R.state(Insert.replace(Bool.pick(List<&2,List<&2,Nat>>,reset,zs,ys),i,2n,X.code(b)))) : L.View}:
  match reset:
    case True{}: assign(b,zs,i,ls)
    case False{}: assign(b,ys,i,ls)

def stage(+b: Bool,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  +m = m
  finish(b,W.exec(half(b),R.start(ls,ys),m),m)

def load(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {stage(b,ls,ys,m) == advance(b,ls,ys,R.owner(a,xs),i,m) : W.Flow}:
  match b:
    case True{}:
      +p = R.owner(a,xs)
      +goal = advance(True{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(True{},Store.get(A.after(1n,half(True{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(True{},Store.get(A.after(3n,half(True{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}
    case False{}:
      +p = R.owner(a,xs)
      +goal = advance(False{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(False{},Store.get(A.after(1n,half(False{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(False{},Store.get(A.after(3n,half(False{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}

def selected(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> W.Flow:
  +f = Store.get(A.after(1n,A.body(outer())),ls,ys,v,m)
  W.leave(W.exec(half(False{}),W.leave(f),m))

def bit(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {L.look(selected(ls,ys,m,W.Flag{b})) == L.look(stage(b,ls,ys,m)) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def by_flag(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+b: Bool,
            flag: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {L.look(W.exec(body(),R.start(ls,ys),m)) == L.look(stage(b,ls,ys,m)) : L.View}:
  +goal = L.look(stage(b,ls,ys,m))
  +entry = selected(ls,ys,m,W.get(ls,3n))
  %Equal.sym(W.Flow,W.exec(W.End{},entry,m),entry,F.end_in(entry,m,W.scratch())) :
    {L.look(_) == goal : L.View}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},flag) :
    {L.look(selected(ls,ys,m,_)) == goal : L.View}
  bit(b,ls,ys,m)
