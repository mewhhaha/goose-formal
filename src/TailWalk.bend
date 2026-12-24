import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./LinkedGuard.bend as G
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCode.bend as C
import ./TailRule.bend as U
import ./TailTests.bend as T
import ./Wasm.bend as W

# The fields before the tail. Local 8 is the answer so far, local 9 the
# next node, local 10 the saved shadow stack.
def piece(+from: Nat,+size: Nat) -> W.Code:
  A.take(size,A.after(from,C.fields()),W.End{})

def headed(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.nodes(p)
  W.SetAt{13n,L.table(h),W.SetAt{9n,h,W.SetAt{8n,W.Flag{True{}},ls}}}

def opened(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(piece(5n,17n),T.start(W.SetAt{8n,W.Flag{True{}},ls},ys,W.EmptyStack{}),m,n)) == T.start(headed(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(T.read(piece(5n,17n),W.SetAt{8n,W.Flag{True{}},ls},ys,_,m,n)) == T.start(headed(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
  {==}

def link(xs: U.Rows(),j: Nat,c: Nat) -> W.Slot:
  W.Full32{S.cell(S.row_at(xs,j),c)}

def first_locals(+a: R.ABI,+xs: U.Rows(),+d: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,link(xs,d,4n),W.SetAt{14n,W.Long{d},headed(R.owner(a,xs),ls)}}}

def first(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,5n) == T.row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(piece(22n,35n),T.start(headed(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) ==
   L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),3n),S.rows(xs)),T.start(first_locals(a,xs,S.cell(S.row_at(ys,i),3n),ls),ys,W.EmptyStack{})) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,5n),T.row(R.owner(a,xs),i),at) :
    {F.path(T.read(piece(22n,35n),headed(R.owner(a,xs),ls),ys,_,m,n)) ==
     L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),3n),S.rows(xs)),T.start(first_locals(a,xs,S.cell(S.row_at(ys,i),3n),ls),ys,W.EmptyStack{})) : W.Flow}
  {==}

def turn(+from: Nat,+size: Nat) -> W.Code:
  A.take(size,A.after(from,C.ops()),W.End{})

# A link is a signed 32-bit word. Its sign decides before it is widened.
def wide(x: Nat) -> Nat:
  S.link(True{},x)

def quit(b: Bool,+ls: W.Locals,+ys: U.Rows()) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{1n,ls,R.state(ys)},T.start(ls,ys,W.EmptyStack{}))

def ended(+x: Nat,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,cur: {W.get(ls,9n) == W.Full32{x} : W.Slot}) ->
  {F.path(W.limited(turn(0n,4n),T.start(ls,ys,W.EmptyStack{}),m,n)) == quit(Cmp.is_lt(Z.compare(wide(x),0n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,9n),W.Full32{x},cur) : {F.path(T.read(turn(0n,4n),ls,ys,_,m,n)) == quit(Cmp.is_lt(Z.compare(wide(x),0n)),ls,ys) : W.Flow}
  %G.zero(x) : {F.path(T.read(turn(0n,4n),ls,ys,W.Full32{x},m,n)) == quit(Cmp.is_lt(_),ls,ys) : W.Flow}
  {==}

# The tail field ends the walk. Its index is read again from the record.
def kept(x: Nat,ls: W.Locals,ys: U.Rows()) -> W.Flow:
  T.start(ls,ys,W.Push{W.Long{wide(x)},W.EmptyStack{}})

def fresh(+x: Nat,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,cur: {W.get(ls,9n) == W.Full32{x} : W.Slot}) ->
  {F.path(W.limited(turn(4n,2n),T.start(ls,ys,W.EmptyStack{}),m,n)) == kept(x,ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,9n),W.Full32{x},cur) : {F.path(T.read(turn(4n,2n),ls,ys,_,m,n)) == kept(x,ls,ys) : W.Flow}
  {==}

def tailed(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+x: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,5n) == T.row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(turn(6n,12n),kept(x,ls,ys),m,n)) == quit(Nat.is_eq(wide(x),S.cell(S.row_at(ys,i),16n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,5n),T.row(R.owner(a,xs),i),at) :
    {F.path(W.limited(A.after(1n,turn(6n,12n)),W.push(_,ls,W.Push{W.Long{wide(x)},W.EmptyStack{}},R.state(ys)),m,n)) == quit(Nat.is_eq(wide(x),S.cell(S.row_at(ys,i),16n)),ls,ys) : W.Flow}
  {==}

def node_locals(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.nodes(p)
  W.SetAt{13n,L.table(h),W.SetAt{11n,h,ls}}

def nodes(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(turn(18n,17n),T.start(ls,ys,W.EmptyStack{}),m,n)) == T.start(node_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(T.read(turn(18n,17n),ls,ys,_,m,n)) == T.start(node_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
  {==}

# Local 11 keeps the address of the field for the test and the next link.
def ready(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,L.field(L.table(L.nodes(p)),j),W.SetAt{14n,W.Long{j},node_locals(p,ls)}}

def addressed(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+x: Nat,+ls: W.Locals,+m: Nat,+n: Nat,cur: {W.get(ls,9n) == W.Full32{x} : W.Slot}) ->
  {F.path(W.limited(turn(35n,16n),T.start(node_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) ==
   L.bounded(Nat.cmp(wide(x),S.rows(xs)),T.start(ready(R.owner(a,xs),wide(x),ls),ys,W.EmptyStack{})) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,9n),W.Full32{x},cur) :
    {F.path(T.read(turn(35n,16n),node_locals(R.owner(a,xs),ls),ys,_,m,n)) ==
     L.bounded(Nat.cmp(wide(x),S.rows(xs)),T.start(ready(R.owner(a,xs),wide(x),ls),ys,W.EmptyStack{})) : W.Flow}
  {==}

# Padding is skipped by its flag. Both nested questions read the type of
# the field through the address in local 11.
def field() -> W.Code:
  A.block(51n,C.ops())

def unused(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(A.take(15n,field(),W.End{}),T.start(ready(R.owner(a,xs),j,ls),ys,W.EmptyStack{}),m,n)) ==
   T.leave(Bool.not(D.active(S.row_at(xs,j))),ready(R.owner(a,xs),j,ls),ys) : W.Flow}:
  {==}

def both() -> W.Code:
  A.block(0n,A.block(15n,field()))

def posed(+from: Nat,+a: R.ABI,+xs: U.Rows(),+j: Nat,ls: W.Locals,ys: U.Rows(),v: W.Slot,m: Nat,n: Nat) -> W.Flow:
  W.limited(A.take(11n,A.after(from,both()),W.End{}),W.push(v,ready(R.owner(a,xs),j,ls),W.EmptyStack{},R.state(ys)),m,n)

def storage(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(12n,both(),W.End{}),T.start(ready(R.owner(a,xs),j,ls),ys,W.EmptyStack{}),m,n)) ==
   T.start(ready(R.owner(a,xs),j,ls),ys,T.ask(T.stored(xs,j),R.owner(a,xs))) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(posed(1n,a,xs,j,ls,ys,_,m,n)) == T.start(ready(R.owner(a,xs),j,ls),ys,T.ask(T.stored(xs,j),R.owner(a,xs))) : W.Flow}
  {==}

def region(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(12n,A.after(15n,both()),W.End{}),T.start(ready(R.owner(a,xs),j,ls),ys,W.EmptyStack{}),m,n)) ==
   T.start(ready(R.owner(a,xs),j,ls),ys,T.ask(T.stored(xs,j),R.owner(a,xs))) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(posed(16n,a,xs,j,ls,ys,_,m,n)) == T.start(ready(R.owner(a,xs),j,ls),ys,T.ask(T.stored(xs,j),R.owner(a,xs))) : W.Flow}
  {==}

def denied() -> W.Code:
  A.take(2n,A.after(13n,both()),W.End{})

def deny(+b: Bool,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(denied(),T.start(ls,ys,W.Push{W.Flag{b},W.EmptyStack{}}),m,n)) == T.leave(Bool.not(b),ls,ys) : W.Flow}:
  {==}

def zero() -> W.Code:
  A.take(3n,A.after(28n,both()),W.End{})

def empty(+w: Nat,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(zero(),T.start(ls,ys,W.Push{W.Long{w},W.EmptyStack{}}),m,n)) == quit(Nat.is_eq(w,0n),ls,ys) : W.Flow}:
  {==}

# A field that does not fit clears the answer and leaves the loop.
def clear() -> W.Code:
  A.after(1n,A.block(15n,field()))

def cleared(+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,old: {W.get(ls,10n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.limited(clear(),T.start(ls,ys,W.EmptyStack{}),m,n)) == W.Jump{3n,W.SetAt{8n,W.Flag{False{}},ls},R.state(ys)} : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,10n),W.Flag{False{}},old) :
    {F.path(W.limited(A.after(5n,clear()),W.push(_,W.SetAt{8n,W.Flag{False{}},ls},W.EmptyStack{},R.state(ys)),m,n)) == W.Jump{3n,W.SetAt{8n,W.Flag{False{}},ls},R.state(ys)} : W.Flow}
  {==}

# The next link replaces local 9 at the end of a pass.
def onward(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(turn(52n,11n),T.start(ready(R.owner(a,xs),j,ls),ys,W.EmptyStack{}),m,n)) ==
   T.start(W.SetAt{9n,link(xs,j,6n),ready(R.owner(a,xs),j,ls)},ys,W.EmptyStack{}) : W.Flow}:
  {==}
