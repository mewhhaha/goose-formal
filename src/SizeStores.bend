import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeClass.bend as D
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./MemoRows.bend as M
import ./Bits.bend as B
import ./Signed.bend as Z
import ./TwoBits.bend as U
import ./MemoInsert.bend as I
import ./SizeLive.bend as L

# The writeback starts at the end of the class decision and finishes
# at the return sequence. Keep the actual setter and its tag guard.
def body() -> W.Code:
  A.take(12n,A.after(45n,C.main()),W.End{})

def advance(ys: List<&2,List<&2,Nat>>,ls: W.Locals,m: Nat,record: W.Slot,i: Nat,v: Nat,buffer: W.Slot) -> W.Flow:
  frame : W.Locals = W.SetAt{4n,W.Long{i},W.SetAt{8n,record,ls}}
  f = W.add64(v,1n,buffer,frame,W.EmptyStack{},R.state(ys))
  W.exec(A.after(9n,body()),f,m)

def assign(order: Cmp,r: L.View) -> L.View:
  +order = order
  +in = Cmp.is_lt(order)
  Bool.pick(L.View,Cmp.is_ge(order),L.SizeStop{},Bool.pick(L.View,in,Bool.pick(L.View,in,r,L.SizeStop{}),L.SizeStop{}))

def selected(+order: Cmp, +miss: Bool, +hit: L.View, +clear: L.View) -> L.View:
  +in = Cmp.is_lt(order)
  +ge = Cmp.is_ge(order)
  Bool.pick(L.View,ge,L.SizeStop{},
    Bool.pick(L.View,in,Bool.pick(L.View,Bool.not(miss),assign(order,hit),
      Bool.pick(L.View,in,Bool.pick(L.View,in,assign(order,clear),L.SizeStop{}),L.SizeStop{})),L.SizeStop{}))

def save(+ys: List<&2,List<&2,Nat>>, +i: Nat, v: Nat, +ls: W.Locals) -> L.View:
  keep = B.truncate(32n,B.expand(W.negative32([],60n),32n))
  low = B.intersect(B.digits(32n,M.bits(ys,i)),keep)
  hi = B.digits(32n,B.low(32n,S.sum(64n,v,1n)))
  bits = B.value(B.union(B.truncate(32n,low),hi))
  L.live(ls,R.state(S.replaced(ys,i,25n,bits)))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
            +m: Nat,+i: Nat,+v: Nat) ->
  {L.look(advance(ys,ls,m,R.owner(a,xs),i,v,R.owner(a,xs))) ==
    selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
       save(ys,i,v,ls),save(M.reset(ys,i,B.low(32n,i)),i,v,ls)) : L.View}:
  {==}

def get(code: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  W.exec(code,W.push(v,ls,W.EmptyStack{},R.state(ys)),m)

def load(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
         +m: Nat,+i: Nat,+v: Nat,
         +r: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         value: {W.get(ls,3n) == W.Long{v} : W.Slot}) ->
  {W.exec(body(),R.start(ls,ys),m) == advance(ys,ls,m,R.owner(a,xs),i,v,R.owner(a,xs)) : W.Flow}:
  +p = R.owner(a,xs)
  +frame : W.Locals = W.SetAt{8n,p,ls}
  +end = advance(ys,ls,m,p,i,v,p)
  %Equal.sym(W.Slot,W.get(ls,0n),p,r) :
    {get(A.after(1n,body()),ls,ys,_,m) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {get(A.after(3n,body()),frame,ys,_,m) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Long{v},value) :
    {get(A.after(7n,body()),W.SetAt{4n,W.Long{i},frame},ys,_,m) == end : W.Flow}
  %r : {advance(ys,ls,m,p,i,v,W.get(ls,0n)) == advance(ys,ls,m,p,i,v,_) : W.Flow}
  {==}

def insert(+ys: List<&2,List<&2,Nat>>, +i: Nat,+c: D.Class,+ls: W.Locals) ->
  {save(ys,i,D.size(c),ls) ==
   L.live(ls,R.state(S.replaced(ys,i,25n,B.value(U.mix(32n,M.bits(ys,i),U.place(32n,0n,3n),U.place(32n,0n,1n+D.size(c))))))) : L.View}:
  match c:
    case D.Class0{}: {==}
    case D.Class1{}: {==}
    case D.Class2{}: {==}

def store(+ys: List<&2,List<&2,Nat>>, +i: Nat,+c: D.Class,+ls: W.Locals) ->
  {save(ys,i,D.size(c),ls) == L.live(ls,R.state(I.replace(ys,i,0n,1n+D.size(c)))) : L.View}:
  %U.insert(32n,0n,M.bits(ys,i),1n+D.size(c)) :
    {save(ys,i,D.size(c),ls) == L.live(ls,R.state(S.replaced(ys,i,25n,B.value(_)))) : L.View}
  insert(ys,i,c,ls)

def emitted(+b: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>, +ls: W.Locals,
            +i: Nat,+c: D.Class) ->
  {selected(LT{},b,save(ys,i,D.size(c),ls),save(zs,i,D.size(c),ls)) ==
   L.live(ls,R.state(I.replace(Bool.pick(List<&2,List<&2,Nat>>,b,zs,ys),i,0n,1n+D.size(c)))) : L.View}:
  match b:
    case True{}: store(zs,i,c,ls)
    case False{}: store(ys,i,c,ls)

def branch(+order: Cmp,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,+p: W.Slot,+i: Nat,+c: D.Class,
           rec: {W.get(ls,0n) == p : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           value: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot}) ->
  {selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
       save(ys,i,D.size(c),ls),save(M.reset(ys,i,B.low(32n,i)),i,D.size(c),ls)) ==
   L.goal(p,i,Bool.pick(D.Reply,Cmp.is_lt(order),D.Sized{c,D.changed(ys,i,c)},D.Failed{})) : L.View}:
  match order:
    case LT{}:
      +b = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
      +zs = M.reset(ys,i,B.low(32n,i))
      +out = R.state(D.changed(ys,i,c))
      +lhs = selected(LT{},b,save(ys,i,D.size(c),ls),save(zs,i,D.size(c),ls))
      %rec : {lhs == L.LiveSize{_,W.Long{i},W.Long{D.size(c)},out} : L.View}
      %key : {lhs == L.LiveSize{W.get(ls,0n),_,W.Long{D.size(c)},out} : L.View}
      %value : {lhs == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,out} : L.View}
      emitted(b,ys,zs,ls,i,c)
    case EQ{}: {==}
    case GT{}: {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +ls: W.Locals,
             +m: Nat,+i: Nat,+c: D.Class,
             +r: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +value: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot},
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(body(),R.start(ls,ys),m)) == L.goal(R.owner(a,xs),i,D.write(i,D.Sized{c,ys})) : L.View}:
  +p = R.owner(a,xs)
  +v = D.size(c)
  +rhs = L.goal(p,i,D.write(i,D.Sized{c,ys}))
  +b = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +hit = save(ys,i,v,ls)
  +clear = save(M.reset(ys,i,B.low(32n,i)),i,v,ls)
  %Equal.sym(W.Flow,W.exec(body(),R.start(ls,ys),m),advance(ys,ls,m,p,i,v,p),load(a,xs,ys,ls,m,i,v,r,key,value)) :
    {L.look(_) == rhs : L.View}
  %Equal.sym(L.View,L.look(advance(ys,ls,m,p,i,v,p)),selected(Nat.cmp(i,S.rows(R.initial(a))),b,hit,clear),
      execute(a,xs,ys,ls,m,i,v)) : {_ == rhs : L.View}
  %length : {selected(Nat.cmp(i,_),b,hit,clear) == rhs : L.View}
  branch(Nat.cmp(i,S.rows(ys)),ys,ls,p,i,c,r,key,value)
