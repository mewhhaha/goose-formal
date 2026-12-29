import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./GuardDeclare.bend as D
import ./GuardScanLimit.bend as Q
import ./FlatScanKind.bend as B
import ./Target.bend as T
import ./TailRule.bend as K
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeGate.bend as H
import ./SizeLoad.bend as L

# Follow the caller's two reads after a positive size result. Slot 5
# first holds the two headers, then the signed field cursor. The
# original header bounds both reads from the revised table.
def code() -> W.Code:
  A.take(89n,B.fields(T.code()),W.End{})

def nodes(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{11n,H.table(h),W.SetAt{5n,h,ls}}

def tables(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.header(p)
  W.SetAt{12n,L.table(h),W.SetAt{5n,h,nodes(p,ls)}}

def initial(ls: W.Locals,d: Nat,j: Nat) -> W.Locals:
  head : W.Locals = W.SetAt{5n,W.Full32{j},W.SetAt{12n,W.Long{d},ls}}
  flags : W.Locals = W.SetAt{6n,W.Flag{False{}},head}
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},flags}}

def target(+xs: K.Rows(),ys: K.Rows(),ls: W.Locals,+d: Nat) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_lt(d,S.rows(xs)),R.start(initial(ls,d,D.first(xs,d)),ys),W.Trap{})

def read(+p: W.Slot,ls: W.Locals,ys: K.Rows(),v: W.Slot,m: Nat) -> W.Flow:
  stack : W.Stack = W.Push{L.base(L.table(L.header(p))),W.EmptyStack{}}
  W.exec(A.after(43n,code()),W.push(v,tables(p,ls),stack,R.state(ys)),m)

def mid(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(L.load(A.after(35n,code()),tables(R.owner(a,xs),ls),ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},
     F.path(read(R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(read(R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),
     F.path(L.load(A.after(56n,code()),tables(R.owner(a,xs),ls),ys,W.Long{D.declaration(ys,i)},m)),W.Trap{}) : W.Flow}:
  {==}

def start(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+d: Nat) ->
  {F.path(L.load(A.after(56n,code()),tables(R.owner(a,xs),ls),ys,W.Long{d},m)) ==
   target(xs,ys,tables(R.owner(a,xs),ls),d) : W.Flow}:
  D.bounds(Nat.cmp(d,S.rows(xs)),R.start(initial(tables(R.owner(a,xs),ls),d,D.first(xs,d)),ys))

def simulate(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
             +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(code(),R.start(ls,ys),m)) ==
   target(xs,ys,tables(R.owner(a,xs),ls),D.declaration(ys,i)) : W.Flow}:
  +p = R.owner(a,xs)
  +t = tables(p,ls)
  +d = D.declaration(ys,i)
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

def entered(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.limited(code(),R.start(ls,ys),m,n)) ==
   target(xs,ys,tables(R.owner(a,xs),ls),D.declaration(ys,i)) : W.Flow}:
  +f = R.start(ls,ys)
  %Equal.sym(W.Flow,W.limited(code(),f,m,n),W.exec(code(),f,m),Q.same(code(),f,m,n,{==})) :
    {F.path(_) == target(xs,ys,tables(R.owner(a,xs),ls),D.declaration(ys,i)) : W.Flow}
  simulate(a,xs,ys,i,ls,m,owner,key,inside)
