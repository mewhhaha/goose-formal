import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./GuardScanCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeGate.bend as H
import ./SizeLoad.bend as L

# The second table read uses the rows returned by cc_size_class.
# The capacity checks use the original receiver header.
def code() -> W.Code:
  A.take(93n,A.after(42n,C.decision()),W.End{})

def nodes(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{11n,H.table(h),W.SetAt{4n,h,ls}}

def tables(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.header(p)
  W.SetAt{12n,L.table(h),W.SetAt{4n,h,nodes(p,ls)}}

def initial(ls: W.Locals,d: Nat,j: Nat) -> W.Locals:
  head : W.Locals = W.SetAt{4n,W.Full32{j},W.SetAt{12n,W.Long{d},ls}}
  flags : W.Locals = W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Flag{False{}},head}}
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},flags}}

def declaration(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),3n)

def first(xs: List<&2,List<&2,Nat>>,d: Nat) -> Nat:
  S.cell(S.row_at(xs,d),4n)

def target(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,+d: Nat) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_lt(d,S.rows(xs)),R.start(initial(ls,d,first(xs,d)),ys),W.Trap{})

def read(+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  stack : W.Stack = W.Push{L.base(L.table(L.header(p))),W.EmptyStack{}}
  W.exec(A.after(43n,code()),W.push(v,tables(p,ls),stack,R.state(ys)),m)

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(L.load(A.after(35n,code()),tables(R.owner(a,xs),ls),ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},
     F.path(read(R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(read(R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),
     F.path(L.load(A.after(56n,code()),tables(R.owner(a,xs),ls),ys,W.Long{declaration(ys,i)},m)),W.Trap{}) : W.Flow}:
  {==}

def bounds(+order: Cmp,+next: W.Flow) ->
  {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),next,W.Trap{})) ==
    Bool.pick(W.Flow,Cmp.is_lt(order),next,W.Trap{}) : W.Flow}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def start(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+d: Nat) ->
  {F.path(L.load(A.after(56n,code()),tables(R.owner(a,xs),ls),ys,W.Long{d},m)) ==
   target(xs,ys,tables(R.owner(a,xs),ls),d) : W.Flow}:
  bounds(Nat.cmp(d,S.rows(xs)),R.start(initial(tables(R.owner(a,xs),ls),d,first(xs,d)),ys))

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(code(),R.start(ls,ys),m)) ==
   target(xs,ys,tables(R.owner(a,xs),ls),declaration(ys,i)) : W.Flow}:
  +p = R.owner(a,xs)
  +t = tables(p,ls)
  +d = declaration(ys,i)
  +end = target(xs,ys,t,d)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +f = F.path(L.load(A.after(35n,code()),t,ys,W.Long{i},m))
  +g = F.path(read(p,ls,ys,W.get(ls,1n),m))
  +out = F.path(L.load(A.after(56n,code()),t,ys,W.Long{d},m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {F.path(L.load(A.after(1n,code()),ls,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {F.path(L.load(A.after(18n,code()),nodes(p,ls),ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(L.load(A.after(35n,code()),t,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Flow,f,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},g),mid(a,xs,ys,ls,m,i)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},F.path(read(p,ls,ys,_,m))) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(read(p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_lt(order),out,W.Trap{}),post(a,xs,ys,ls,m,i)) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},_) == end : W.Flow}
  Equal.trans(W.Flow,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),out,W.Trap{})),
    out,end,L.active(order,out,inside),start(a,xs,ys,ls,m,d))
