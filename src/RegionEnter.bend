import Base
import ./SizeLoad.bend as Y
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./SizeReturn.bend as R
import ./CodeSplit.bend as A

# The bounds check uses the original header. The final row address
# still reads from the current Revising state.
def frame(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = Y.header(p)
  W.SetAt{4n,Y.table(h),W.SetAt{7n,h,ls}}

def ready(+p: W.Slot,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,Y.addr(Y.table(Y.header(p)),i),frame(p,ls)}

def source(c: W.Code) -> W.Code:
  A.take(31n,A.after(1n,C.choice()),W.Block{c,W.End{}})

def advance(+c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.leave(Y.load(A.after(1n,source(c)),ls,ys,p,m))

def check(+c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,m: Nat) -> W.Flow:
  W.leave(Y.load(A.after(18n,source(c)),frame(p,ls),ys,slot,m))

def offset(+c: W.Code,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,m: Nat) -> W.Flow:
  +stack : W.Stack = W.Push{Y.base(Y.table(Y.header(p))),W.EmptyStack{}}
  W.leave(W.exec(A.after(26n,source(c)),W.push(slot,frame(p,ls),stack,R.state(ys)),m))

def run(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.leave(W.exec(W.Block{c,W.End{}},R.start(ls,ys),m))

def pre(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+c: W.Code) ->
  {F.path(advance(c,R.owner(a,xs),ls,ys,m)) == F.path(check(c,R.owner(a,xs),ls,ys,W.get(ls,1n),m)) : W.Flow}:
  {==}

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+c: W.Code,+i: Nat) ->
  {F.path(check(c,R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},F.path(offset(c,R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+c: W.Code,+i: Nat) ->
  {F.path(offset(c,R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),F.path(run(c,ready(R.owner(a,xs),i,ls),ys,m)),W.Trap{}) : W.Flow}:
  {==}

def prepare(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,
            +c: W.Code,+i: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            +key: {W.get(ls,1n) == W.Long{i} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.leave(W.exec(source(c),R.start(ls,ys),m))) == F.path(run(c,ready(R.owner(a,xs),i,ls),ys,m)) : W.Flow}:
  +p = R.owner(a,xs)
  +end = F.path(run(c,ready(p,i,ls),ys,m))
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +g = F.path(offset(c,p,ls,ys,W.get(ls,1n),m))
  +f = F.path(check(c,p,ls,ys,W.Long{i},m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {F.path(advance(c,_,ls,ys,m)) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(advance(c,p,ls,ys,m)),F.path(check(c,p,ls,ys,W.get(ls,1n),m)),
    pre(a,xs,ys,ls,m,c)) : {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(check(c,p,ls,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Flow,f,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},g),mid(a,xs,ys,ls,m,c,i)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},F.path(offset(c,p,ls,ys,_,m))) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(offset(c,p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_lt(order),end,W.Trap{}),
    post(a,xs,ys,ls,m,c,i)) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},_) == end : W.Flow}
  Y.active(order,end,inside)
