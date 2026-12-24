import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizePredicate.bend as E
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCode.bend as C
import ./TailFlow.bend as N
import ./TailRule.bend as U
import ./Wasm.bend as W

# The row of the record is addressed once. Every later read of it uses
# this address on the current table.
def row(p: W.Slot,i: Nat) -> W.Slot:
  L.addr(L.table(L.types(p)),i)

def piece(+from: Nat,+size: Nat) -> W.Code:
  A.take(size,A.after(from,C.search()),W.End{})

def start(ls: W.Locals,ys: U.Rows(),s: W.Stack) -> W.Flow:
  W.Run{ls,s,R.state(ys)}

def read(+c: W.Code,ls: W.Locals,ys: U.Rows(),v: W.Slot,m: Nat,n: Nat) -> W.Flow:
  W.limited(A.after(1n,c),W.push(v,ls,W.EmptyStack{},R.state(ys)),m,n)

def leave(b: Bool,+ls: W.Locals,+ys: U.Rows()) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{0n,ls,R.state(ys)},start(ls,ys,W.EmptyStack{}))

def kind(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
         at: {W.get(ls,5n) == row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(piece(0n,11n),start(ls,ys,W.EmptyStack{}),m,n)) == leave(Nat.is_ne(S.cell(S.row_at(ys,i),0n),8n),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,5n),row(R.owner(a,xs),i),at) :
    {F.path(read(piece(0n,11n),ls,ys,_,m,n)) == leave(Nat.is_ne(S.cell(S.row_at(ys,i),0n),8n),ls,ys) : W.Flow}
  {==}

def declared(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
             at: {W.get(ls,5n) == row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(piece(15n,13n),start(ls,ys,W.EmptyStack{}),m,n)) ==
   leave(Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),3n),0n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,5n),row(R.owner(a,xs),i),at) :
    {F.path(read(piece(15n,13n),ls,ys,_,m,n)) == leave(Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),3n),0n)),ls,ys) : W.Flow}
  {==}

def ended(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
          at: {W.get(ls,5n) == row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(piece(28n,13n),start(ls,ys,W.EmptyStack{}),m,n)) ==
   leave(Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),16n),0n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,5n),row(R.owner(a,xs),i),at) :
    {F.path(read(piece(28n,13n),ls,ys,_,m,n)) == leave(Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),16n),0n)),ls,ys) : W.Flow}
  {==}

def at(+from: Nat,+k: C.Kit,child: W.Code,c: W.Code) -> W.Code:
  A.after(from,C.inner(k,child,c))

# The receiver and a key, as operands of a nested search.
def ask(j: Nat,p: W.Slot) -> W.Stack:
  W.Push{W.Long{j},W.Push{p,W.EmptyStack{}}}

def pair(+x: Nat) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{x},W.End{}}}

def second(+x: Nat,ls: W.Locals,ys: U.Rows(),+p: W.Slot,v: W.Slot,m: Nat,n: Nat) -> W.Flow:
  W.limited(W.End{},W.push(v,ls,W.Push{p,W.EmptyStack{}},R.state(ys)),m,n)

def operands(+a: R.ABI,+xs: U.Rows(),+j: Nat,+x: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,x) == W.Long{j} : W.Slot}) ->
  {F.path(W.limited(pair(x),start(ls,ys,W.EmptyStack{}),m,n)) == start(ls,ys,ask(j,R.owner(a,xs))) : W.Flow}:
  +want = start(ls,ys,ask(j,R.owner(a,xs)))
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) : {F.path(read(pair(x),ls,ys,_,m,n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,x),W.Long{j},key) : {F.path(second(x,ls,ys,R.owner(a,xs),_,m,n)) == want : W.Flow}
  {==}

# The tail field is found through the node table: local 12 first keeps the
# table, then the type that the field stores.
def tables(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.nodes(p)
  W.SetAt{12n,L.table(h),W.SetAt{6n,h,ls}}

def opened(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(piece(47n,17n),start(ls,ys,W.EmptyStack{}),m,n)) == start(tables(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {F.path(read(piece(47n,17n),ls,ys,_,m,n)) == start(tables(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
  {==}

def tail_locals(+p: W.Slot,+j: Nat,+k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Long{k},W.SetAt{13n,W.Long{j},tables(p,ls)}}

def stored(xs: U.Rows(),j: Nat) -> Nat:
  D.wide(S.row_at(xs,j),10n)

def found(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
          at: {W.get(ls,5n) == row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.limited(piece(64n,34n),start(tables(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) ==
   L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),16n),S.rows(xs)),
     start(tail_locals(R.owner(a,xs),S.cell(S.row_at(ys,i),16n),stored(xs,S.cell(S.row_at(ys,i),16n)),ls),ys,W.EmptyStack{})) : W.Flow}:
  +ws = tables(R.owner(a,xs),ls)
  %Equal.sym(W.Slot,W.get(ls,5n),row(R.owner(a,xs),i),at) :
    {F.path(read(piece(64n,34n),ws,ys,_,m,n)) == L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),16n),S.rows(xs)),
       start(tail_locals(R.owner(a,xs),S.cell(S.row_at(ys,i),16n),stored(xs,S.cell(S.row_at(ys,i),16n)),ls),ys,W.EmptyStack{})) : W.Flow}
  {==}

def stopped(+t: W.Code,+b: Bool,+g: W.Flow,+h: W.Flow,+m: Nat,+n: Nat,two: {F.path(W.limited(t,g,m,n)) == h : W.Flow}) ->
  {F.path(W.limited(t,Bool.pick(W.Flow,b,W.Trap{},g),m,n)) == Bool.pick(W.Flow,b,W.Trap{},h) : W.Flow}:
  match b:
    case False{}: two
    case True{}:
      %J.stop_at(t,m,n) : {F.path(_) == W.Trap{} : W.Flow}
      {==}

# Two pieces of one read, where the first one can already trap.
def guarded(+a: J.Prefix,+t: W.Code,+f: W.Flow,+b: Bool,+g: W.Flow,+h: W.Flow,+m: Nat,+n: Nat,
            one: {F.path(W.limited(J.emit(a,W.End{}),f,m,n)) == Bool.pick(W.Flow,b,W.Trap{},g) : W.Flow},
            two: {F.path(W.limited(t,g,m,n)) == h : W.Flow}) ->
  {F.path(W.limited(J.emit(a,t),f,m,n)) == Bool.pick(W.Flow,b,W.Trap{},h) : W.Flow}:
  +x = W.limited(J.emit(a,W.End{}),f,m,n)
  +want = Bool.pick(W.Flow,b,W.Trap{},h)
  %Equal.sym(W.Flow,W.limited(J.emit(a,t),f,m,n),W.limited(t,x,m,n),J.compose_at(a,t,f,m,n)) : {F.path(_) == want : W.Flow}
  %Equal.sym(W.Flow,F.path(W.limited(t,x,m,n)),F.path(W.limited(t,Bool.pick(W.Flow,b,W.Trap{},g),m,n)),
    F.exec_at(t,x,m,n,Bool.pick(W.Flow,b,W.Trap{},g),one)) : {_ == want : W.Flow}
  stopped(t,b,g,h,m,n,two)

# One cell of the type row that local 12 names, read from the current table.
def types_locals(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.types(p)
  W.SetAt{13n,L.table(h),W.SetAt{6n,h,ls}}

# Is the stored type a growing array? Each load tests the bound again.
def arm(+c: W.Code) -> W.Code:
  match c:
    case W.If32{x,_,_}: x
    case _: W.End{}

def otherwise(+c: W.Code) -> W.Code:
  match c:
    case W.If32{_,y,_}: y
    case _: W.End{}

def kinds() -> W.Code:
  arm(A.after(101n,C.search()))

def modes() -> W.Code:
  arm(A.after(102n,C.search()))

def others() -> W.Code:
  otherwise(A.after(41n,modes()))

# The three loads differ only in the line that they would report.
def load(site: Nat) -> W.Code:
  match site:
    case 0n: kinds()
    case 1n: modes()
    case 2n+_: others()

def header(+site: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(17n,load(site),W.End{}),start(ls,ys,W.EmptyStack{}),m,n)) == start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  match site:
    case 0n:
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) : {F.path(read(A.take(17n,kinds(),W.End{}),ls,ys,_,m,n)) == start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
      {==}
    case 1n:
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) : {F.path(read(A.take(17n,modes(),W.End{}),ls,ys,_,m,n)) == start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
      {==}
    case 2n+s:
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) : {F.path(read(A.take(17n,others(),W.End{}),ls,ys,_,m,n)) == start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}
      {==}

# The key is tested and read once more before the address is formed.
def tested(+site: Nat) -> W.Code:
  A.take(8n,A.after(17n,load(site)),W.End{})

def on_base(p: W.Slot,ls: W.Locals,ys: U.Rows()) -> W.Flow:
  start(ls,ys,L.base(L.table(L.types(p))))

def over(+a: R.ABI,+xs: U.Rows(),ys: U.Rows(),k: Nat,ls: W.Locals) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(k,S.rows(R.initial(a)))),W.Trap{},on_base(R.owner(a,xs),ls,ys))

def bound(+site: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(tested(site),start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) == over(a,xs,ys,k,types_locals(R.owner(a,xs),ls)) : W.Flow}:
  match site:
    case 0n:
      %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {F.path(read(tested(0n),types_locals(R.owner(a,xs),ls),ys,_,m,n)) == over(a,xs,ys,k,types_locals(R.owner(a,xs),ls)) : W.Flow}
      {==}
    case 1n:
      %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {F.path(read(tested(1n),types_locals(R.owner(a,xs),ls),ys,_,m,n)) == over(a,xs,ys,k,types_locals(R.owner(a,xs),ls)) : W.Flow}
      {==}
    case 2n+s:
      %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {F.path(read(tested(2n),types_locals(R.owner(a,xs),ls),ys,_,m,n)) == over(a,xs,ys,k,types_locals(R.owner(a,xs),ls)) : W.Flow}
      {==}

def column(+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),ls: W.Locals,v: W.Slot,+m: Nat,+n: Nat) -> W.Flow:
  F.path(W.limited(A.after(1n,c),W.push(v,ls,L.base(L.table(L.types(R.owner(a,xs)))),R.state(ys)),m,n))

def cell(+a: R.ABI,+ys: U.Rows(),+ls: W.Locals,+k: Nat,v: W.Slot) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(k,S.rows(R.initial(a)))),start(ls,ys,W.Push{v,W.EmptyStack{}}),W.Trap{})

def at_kind(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(A.after(25n,kinds()),on_base(R.owner(a,xs),ls,ys),m,n)) ==
   cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),0n),5n)}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {column(A.after(25n,kinds()),a,xs,ys,ls,_,m,n) == cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),0n),5n)}) : W.Flow}
  {==}

def at_mode(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(A.take(16n,A.after(25n,modes()),W.End{}),on_base(R.owner(a,xs),ls,ys),m,n)) ==
   cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),9n),3n)}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {column(A.take(16n,A.after(25n,modes()),W.End{}),a,xs,ys,ls,_,m,n) == cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),9n),3n)}) : W.Flow}
  {==}

def at_other(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(A.after(25n,others()),on_base(R.owner(a,xs),ls,ys),m,n)) ==
   cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),9n),4n)}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {column(A.after(25n,others()),a,xs,ys,ls,_,m,n) == cell(a,ys,ls,k,W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),9n),4n)}) : W.Flow}
  {==}

def spelled(+site: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(J.emit(J.prefix(A.take(17n,load(site),W.End{})),W.End{}),start(ls,ys,W.EmptyStack{}),m,n)) == start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}) : W.Flow}:
  match site:
    case 0n: header(0n,a,xs,ys,ls,m,n,rec)
    case 1n: header(1n,a,xs,ys,ls,m,n,rec)
    case 2n+_: header(2n,a,xs,ys,ls,m,n,rec)

def bounded(+site: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(J.emit(J.prefix(tested(site)),W.End{}),start(types_locals(R.owner(a,xs),ls),ys,W.EmptyStack{}),m,n)) == over(a,xs,ys,k,types_locals(R.owner(a,xs),ls)) : W.Flow}:
  match site:
    case 0n: bound(0n,a,xs,ys,k,ls,m,n,at)
    case 1n: bound(1n,a,xs,ys,k,ls,m,n,at)
    case 2n+_: bound(2n,a,xs,ys,k,ls,m,n,at)

def ahead(+x: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+h: W.Flow,+m: Nat,+n: Nat,
          one: {F.path(W.limited(J.emit(x,W.End{}),f,m,n)) == g : W.Flow},two: {F.path(W.limited(t,g,m,n)) == h : W.Flow}) ->
  {F.path(W.limited(J.emit(x,t),f,m,n)) == h : W.Flow}:
  +u = W.limited(J.emit(x,W.End{}),f,m,n)
  %Equal.sym(W.Flow,W.limited(J.emit(x,t),f,m,n),W.limited(t,u,m,n),J.compose_at(x,t,f,m,n)) : {F.path(_) == h : W.Flow}
  Equal.trans(W.Flow,F.path(W.limited(t,u,m,n)),F.path(W.limited(t,g,m,n)),h,F.exec_at(t,u,m,n,g,one),two)

def fetched(+site: Nat,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+ls: W.Locals,+v: W.Slot,+m: Nat,+n: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},at: {W.get(ls,12n) == W.Long{k} : W.Slot},
            last: {F.path(W.limited(c,on_base(R.owner(a,xs),types_locals(R.owner(a,xs),ls),ys),m,n)) == cell(a,ys,types_locals(R.owner(a,xs),ls),k,v) : W.Flow}) ->
  {F.path(W.limited(J.emit(J.prefix(A.take(17n,load(site),W.End{})),J.emit(J.prefix(tested(site)),c)),start(ls,ys,W.EmptyStack{}),m,n)) ==
   L.bounded(Nat.cmp(k,S.rows(R.initial(a))),start(types_locals(R.owner(a,xs),ls),ys,W.Push{v,W.EmptyStack{}})) : W.Flow}:
  +ws = types_locals(R.owner(a,xs),ls)
  +g = start(ws,ys,W.EmptyStack{})
  +h = L.bounded(Nat.cmp(k,S.rows(R.initial(a))),start(ws,ys,W.Push{v,W.EmptyStack{}}))
  ahead(J.prefix(A.take(17n,load(site),W.End{})),J.emit(J.prefix(tested(site)),c),start(ls,ys,W.EmptyStack{}),g,h,m,n,
    spelled(site,a,xs,ys,ls,m,n,rec),guarded(J.prefix(tested(site)),c,g,Cmp.is_ge(Nat.cmp(k,S.rows(R.initial(a)))),on_base(R.owner(a,xs),ws,ys),cell(a,ys,ws,k,v),m,n,
      bounded(site,a,xs,ys,k,ls,m,n,at),last))
