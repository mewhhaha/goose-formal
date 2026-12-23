import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./RelativeCode.bend as C
import ./RelativeEnter.bend as N
import ./RelativeLoop.bend as U
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# Everything before the loop: the cursor of the first field. It stays
# at minus one for a type without fields.
def prefix() -> W.Code:
  A.take(5n,C.scan(),W.End{})

def join(+op: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(C.fields(op),f,m) == W.exec(U.loop(op),W.exec(prefix(),f,m),m) : W.Flow}:
  J.compose(J.prefix(prefix()),U.loop(op),f,m)

def start(ls: W.Locals,v: W.Slot) -> W.Locals:
  W.SetAt{9n,W.Flag{False{}},W.SetAt{15n,v,ls}}

def none(ls: W.Locals) -> W.Locals:
  start(ls,W.Limit{True{},0n})

def inline(ls: W.Locals,row: List<&2,Nat>) -> W.Locals:
  start(W.SetAt{15n,W.Limit{True{},0n},ls},W.Long{S.cell(row,4n)})

def node(+p: W.Slot,ls: W.Locals,+decl: Nat) -> W.Locals:
  +h = L.nodes(p)
  W.SetAt{17n,W.Long{decl},W.SetAt{16n,L.table(h),W.SetAt{9n,h,W.SetAt{15n,W.Limit{True{},0n},ls}}}}

def deep(+p: W.Slot,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> W.Locals:
  +decl = S.cell(row,3n)
  start(node(p,ls,decl),W.Long{D.wide(S.row_at(xs,decl),4n)})

# The compiler keeps the record and the variant test apart, with one
# copy of the declaration load in each.
def select(+k: Nat,+sign: Cmp,+none: W.Flow,+inline: W.Flow,+one: W.Flow,+two: W.Flow) -> W.Flow:
  +last = Bool.pick(W.Flow,Nat.is_ne(k,13n),none,inline)
  +variant = Bool.pick(W.Flow,Nat.is_ne(k,9n),last,Bool.pick(W.Flow,Cmp.is_lt(sign),last,two))
  Bool.pick(W.Flow,Nat.is_ne(k,8n),variant,Bool.pick(W.Flow,Cmp.is_lt(sign),variant,one))

def begin(+ls: W.Locals,+row: List<&2,Nat>,+ys: List<&2,List<&2,Nat>>,one: W.Flow,two: W.Flow) -> W.Flow:
  select(S.cell(row,0n),Z.compare(S.cell(row,3n),0n),R.start(none(ls),ys),R.start(inline(ls,row),ys),one,two)

def first() -> W.Code:
  A.block(2n,C.scan())

def other() -> W.Code:
  A.block(1n,first())

# A declared type resumes here with its receiver on the stack.
def fetch(c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  L.start(A.after(25n,c),W.SetAt{15n,W.Limit{True{},0n},ls},ys,p,W.EmptyStack{},m)

def record(p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  F.path(W.exec(A.after(3n,prefix()),W.leave(W.exec(A.after(1n,first()),W.leave(fetch(A.block(0n,first()),p,ls,ys,m)),m)),m))

def variant(p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  F.path(W.exec(A.after(3n,prefix()),W.leave(W.leave(W.exec(A.after(1n,other()),W.leave(fetch(A.block(0n,other()),p,ls,ys,m)),m))),m))

def evaluate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(prefix(),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   begin(N.ready(R.owner(a,xs),i,ls),S.row_at(ys,i),ys,record(W.get(ls,0n),N.ready(R.owner(a,xs),i,ls),ys,m),
     variant(W.get(ls,0n),N.ready(R.owner(a,xs),i,ls),ys,m)) : W.Flow}:
  {==}

def end(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals) -> W.Flow:
  L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),3n),S.rows(xs)),
    R.start(deep(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),xs,S.row_at(ys,i)),ys))

def recorded(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {record(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),ys,m) == end(a,xs,ys,i,ls) : W.Flow}:
  {==}

def varied(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {variant(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),ys,m) == end(a,xs,ys,i,ls) : W.Flow}:
  {==}

def prepare(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.exec(prefix(),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   begin(N.ready(R.owner(a,xs),i,ls),S.row_at(ys,i),ys,end(a,xs,ys,i,ls),end(a,xs,ys,i,ls)) : W.Flow}:
  +p = R.owner(a,xs)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +x = end(a,xs,ys,i,ls)
  +goal = begin(v,row,ys,x,x)
  %Equal.sym(W.Flow,F.path(W.exec(prefix(),R.start(v,ys),m)),
    begin(v,row,ys,record(W.get(ls,0n),v,ys,m),variant(W.get(ls,0n),v,ys,m)),evaluate(a,xs,ys,i,ls,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {begin(v,row,ys,record(_,v,ys,m),variant(_,v,ys,m)) == goal : W.Flow}
  %Equal.sym(W.Flow,record(p,v,ys,m),x,recorded(a,xs,ys,i,ls,m)) : {begin(v,row,ys,_,variant(p,v,ys,m)) == goal : W.Flow}
  %Equal.sym(W.Flow,variant(p,v,ys,m),x,varied(a,xs,ys,i,ls,m)) : {begin(v,row,ys,x,_) == goal : W.Flow}
  {==}
