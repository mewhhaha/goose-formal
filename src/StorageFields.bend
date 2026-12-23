import Base
import ./Bits.bend as B
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageEnter.bend as N
import ./StorageFetch.bend as H
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# Everything before the loop: the open-variant exit, then the cursor of
# the first field, which stays at minus one when there is none.
def prefix() -> W.Code:
  A.take(6n,C.fields(),W.End{})

def join(+op: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(C.rest(op),f,m) == W.exec(U.loop(op),W.exec(prefix(),f,m),m) : W.Flow}:
  J.compose(J.prefix(prefix()),U.loop(op),f,m)

def start(ls: W.Locals,v: W.Slot) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},W.SetAt{10n,v,ls}}

def node(+p: W.Slot,ls: W.Locals,+decl: Nat) -> W.Locals:
  +h = L.nodes(p)
  W.SetAt{12n,W.Long{decl},W.SetAt{11n,L.table(h),W.SetAt{6n,h,W.SetAt{10n,W.Limit{True{},0n},ls}}}}

def open(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,W.SetAt{5n,W.Flag{False{}},ls},R.state(ys)}

def select(+k: Nat,+shut: Bool,+sign: Cmp,+stop: W.Flow,+none: W.Flow,+inline: W.Flow,+deep: W.Flow) -> W.Flow:
  +last = Bool.pick(W.Flow,Nat.is_ne(k,13n),none,inline)
  +decl = Bool.pick(W.Flow,Cmp.is_lt(sign),last,deep)
  +first = Bool.pick(W.Flow,Nat.is_eq(k,8n),decl,Bool.pick(W.Flow,Nat.is_ne(k,9n),last,decl))
  Bool.pick(W.Flow,Nat.is_ne(k,9n),first,Bool.pick(W.Flow,shut,first,stop))

def none(ls: W.Locals) -> W.Locals:
  start(ls,W.Limit{True{},0n})

def inline(ls: W.Locals,row: List<&2,Nat>) -> W.Locals:
  start(W.SetAt{10n,W.Limit{True{},0n},ls},W.Long{S.cell(row,4n)})

def deep(+p: W.Slot,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> W.Locals:
  +decl = S.cell(row,3n)
  start(node(p,ls,decl),W.Long{D.wide(S.row_at(xs,decl),4n)})

def begin(+ls: W.Locals,+row: List<&2,Nat>,+ys: List<&2,List<&2,Nat>>,far: W.Flow) -> W.Flow:
  select(S.cell(row,0n),Nat.is_eq(B.single(31n,S.cell(row,5n)),0n),Z.compare(S.cell(row,3n),0n),
    open(ls,ys),R.start(none(ls),ys),R.start(inline(ls,row),ys),far)

# A declared record resumes here with its receiver on the stack.
def load(p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  +pair = A.block(3n,C.fields())
  +st : W.Flow = W.push(p,W.SetAt{10n,W.Limit{True{},0n},ls},W.EmptyStack{},R.state(ys))
  x = W.leave(W.exec(A.after(15n,A.body(pair)),st,m))
  F.path(W.exec(A.after(4n,prefix()),W.leave(W.exec(A.after(1n,pair),x,m)),m))

def evaluate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(prefix(),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   begin(N.ready(R.owner(a,xs),i,ls),S.row_at(ys,i),ys,load(W.get(ls,0n),N.ready(R.owner(a,xs),i,ls),ys,m)) : W.Flow}:
  {==}

def loaded(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {load(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),ys,m) ==
   L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),3n),S.rows(xs)),
     R.start(deep(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),xs,S.row_at(ys,i)),ys)) : W.Flow}:
  {==}
