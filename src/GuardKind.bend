import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./GuardScanCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLoad.bend as L

# The guard evaluates the kind before deciding whether to call the size
# query. Its table header is rooted in the receiver's original rows.
def code() -> W.Code:
  A.take(39n,C.decision(),W.End{})

def ready(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.header(p)
  W.SetAt{11n,L.table(h),W.SetAt{4n,h,ls}}

def kind(ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n)

def tested(+ys: List<&2,List<&2,Nat>>,ls: W.Locals,i: Nat) -> W.Flow:
  W.push(W.Flag{kind(ys,i)},ls,W.EmptyStack{},R.state(ys))

def read(+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  stack : W.Stack = W.Push{L.base(L.table(L.header(p))),W.EmptyStack{}}
  W.exec(A.after(26n,code()),W.push(v,ready(p,ls),stack,R.state(ys)),m)

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(L.load(A.after(18n,code()),ready(R.owner(a,xs),ls),ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},
     F.path(read(R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(read(R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),tested(ys,ready(R.owner(a,xs),ls),i),W.Trap{}) : W.Flow}:
  {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(code(),R.start(ls,ys),m)) == tested(ys,ready(R.owner(a,xs),ls),i) : W.Flow}:
  +p = R.owner(a,xs)
  +t = ready(p,ls)
  +end = tested(ys,t,i)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +f = F.path(L.load(A.after(18n,code()),t,ys,W.Long{i},m))
  +g = F.path(read(p,ls,ys,W.get(ls,1n),m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {F.path(L.load(A.after(1n,code()),ls,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(L.load(A.after(18n,code()),t,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Flow,f,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},g),mid(a,xs,ys,ls,m,i)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},F.path(read(p,ls,ys,_,m))) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(read(p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_lt(order),end,W.Trap{}),post(a,xs,ys,ls,m,i)) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},_) == end : W.Flow}
  L.active(order,end,inside)
