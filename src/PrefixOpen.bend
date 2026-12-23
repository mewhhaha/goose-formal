import Base
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./PrefixCode.bend as C
import ./PrefixRule.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGate.bend as G
import ./SizeLive.bend as L
import ./SizeLoad.bend as H
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# From the root test to the first field: load the type row, compare its
# kind with a struct and an enum, and read the declaration's first link.
def code(ops: W.Code) -> W.Code:
  A.after(7n,C.rooted(ops))

def pushed(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,s: W.Stack,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,s,R.state(ys)),m)

def frame(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{10n,H.table(h),W.SetAt{5n,h,ls}}

def typed(+p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,H.addr(H.table(H.header(p)),i),frame(p,ls)}

def noded(+p: W.Slot,+i: Nat,+d: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  +h = G.header(p)
  W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Full32{j},W.SetAt{11n,W.Long{d},W.SetAt{10n,G.table(h),W.SetAt{6n,h,typed(p,i,ls)}}}}}

def kind(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),0n)

def declaration(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),3n)

def link(xs: List<&2,List<&2,Nat>>,d: Nat) -> Nat:
  S.cell(S.row_at(xs,d),4n)

# A bounds check, followed by the check of the row that is read.
def within(+order: Cmp,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),f,W.Trap{}))

def record(ops: W.Code,+p: W.Slot,+i: Nat,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,m: Nat) -> W.Flow:
  pushed(A.after(2n,C.record(ops)),typed(p,i,ls),ys,slot,W.EmptyStack{},m)

def kinds(struct: Bool,enum: Bool,+none: W.Flow,+some: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,struct,some,Bool.pick(W.Flow,Bool.not(enum),none,some))

def compared(+ops: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(pushed(A.after(26n,code(ops)),frame(R.owner(a,xs),ls),ys,W.Long{i},
      W.Push{H.base(H.table(H.header(R.owner(a,xs)))),W.EmptyStack{}},m)) ==
    Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(i,S.rows(R.initial(a)))),
      kinds(Nat.is_eq(kind(ys,i),8n),Nat.is_eq(kind(ys,i),9n),R.start(typed(R.owner(a,xs),i,ls),ys),
        F.path(W.leave(record(ops,R.owner(a,xs),i,ls,ys,W.get(ls,0n),m)))),W.Trap{}) : W.Flow}:
  {==}

def load(+ops: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
         +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.exec(code(ops),R.start(ls,ys),m)) ==
    within(Nat.cmp(i,S.rows(R.initial(a))),
      kinds(Nat.is_eq(kind(ys,i),8n),Nat.is_eq(kind(ys,i),9n),R.start(typed(R.owner(a,xs),i,ls),ys),
        F.path(W.leave(record(ops,R.owner(a,xs),i,ls,ys,R.owner(a,xs),m))))) : W.Flow}:
  +p = R.owner(a,xs)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +k = Nat.is_eq(kind(ys,i),8n)
  +e = Nat.is_eq(kind(ys,i),9n)
  +none = R.start(typed(p,i,ls),ys)
  +out = within(order,kinds(k,e,none,F.path(W.leave(record(ops,p,i,ls,ys,p,m)))))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {F.path(pushed(A.after(1n,code(ops)),ls,ys,_,W.EmptyStack{},m)) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(pushed(A.after(18n,code(ops)),frame(p,ls),ys,_,W.EmptyStack{},m)) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},
      F.path(pushed(A.after(26n,code(ops)),frame(p,ls),ys,_,W.Push{H.base(H.table(H.header(p))),W.EmptyStack{}},m))) == out : W.Flow}
  %rec : {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},
      F.path(pushed(A.after(26n,code(ops)),frame(p,ls),ys,W.Long{i},W.Push{H.base(H.table(H.header(p))),W.EmptyStack{}},m))) ==
    within(order,kinds(k,e,none,F.path(W.leave(record(ops,p,i,ls,ys,_,m))))) : W.Flow}
  {==}

def first(+ops: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(record(ops,R.owner(a,xs),i,ls,ys,R.owner(a,xs),m)) ==
    within(Nat.cmp(declaration(ys,i),S.rows(xs)),
      F.path(W.exec(C.scan(ops),R.start(noded(R.owner(a,xs),i,declaration(ys,i),link(xs,declaration(ys,i)),ls),ys),m))) : W.Flow}:
  {==}
