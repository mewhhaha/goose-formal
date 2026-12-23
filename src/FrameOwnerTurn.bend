import Base
import ./ByteCallCode.bend as C
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteCallEntry.bend as E
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./FrameOwnerCode.bend as O
import ./FrameOwnerLast.bend as L
import ./RoundFlow.bend as R
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The registers at the loop header. Only the receiver and the cursor
# are known; the others keep whatever the previous visit left there.
def base(p: W.Slot,j: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),
    W.SetAt{9n,W.Long{j},W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),
    W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}}}}}}

# The kind test copies its arguments, and saves the empty alias list.
def asked(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Flag{False{}},W.SetAt{12n,W.Long{j},W.SetAt{4n,p,base(p,j,ls)}}}

def below(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{0n},asked(p,j,ls)}

def above(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{0n},W.SetAt{6n,E.types(p),asked(p,j,ls)}}

def known(+p: W.Slot,+j: Nat,k: Nat,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  W.SetAt{10n,W.Long{k},W.SetAt{13n,T.table(h),W.SetAt{4n,h,W.SetAt{6n,h,asked(p,j,ls)}}}}

# The inlined kind test: a negative or unknown type has kind zero.
def kind(negative: Bool,past: Bool,inside: Bool,record: Bool,below: W.Flow,above: W.Flow,yes: W.Flow,no: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,negative,below,Bool.pick(W.Flow,Bool.not(past),
    Bool.pick(W.Flow,inside,Bool.pick(W.Flow,Bool.not(record),no,yes),W.Trap{}),above))

def round(+b: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  R.inner(O.ops(b),C.start(ls,ys),m)

def called(+b: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) -> W.Flow:
  args : W.Stack = W.Push{W.Long{j},W.Push{T.owner(a,xs),W.EmptyStack{}}}
  R.inner(b,W.enter(2n,args,W.shared(ls),C.state(ys)),m)

def resumed(+b: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  R.inner(A.after(13n,O.ops(b)),W.leave(R.inner(A.after(3n,O.asking(b)),f,m)),m)

def visit(+b: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {G.path(round(b,base(T.owner(a,xs),j,ls),ys,m)) ==
   kind(Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,S.rows(T.initial(a)))),Nat.is_lt(j,S.rows(T.initial(a))),
     Nat.is_eq(D.cell(ys,j,0n),8n),W.Jump{1n,below(T.owner(a,xs),j,ls),C.state(ys)},W.Jump{1n,above(T.owner(a,xs),j,ls),C.state(ys)},
     G.path(resumed(b,W.resume(called(b,a,xs,ys,j,ls,m),known(T.owner(a,xs),j,D.cell(ys,j,0n),ls)),m)),
     W.Jump{1n,known(T.owner(a,xs),j,D.cell(ys,j,0n),ls),C.state(ys)}) : W.Flow}:
  match a:
    case T.At{r,d,h,e,g,zs}: {==}

# The tail of the record: its declaration in the current type table,
# then the type of that node.
def tested(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  W.SetAt{12n,T.table(h),W.SetAt{4n,h,ls}}

def moved(+p: W.Slot,t: Nat,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  +l = T.links(p)
  W.SetAt{13n,W.Long{t},W.SetAt{13n,T.table(h),W.SetAt{4n,h,W.SetAt{12n,T.table(l),W.SetAt{4n,l,tested(p,ls)}}}}}

def load(+o: Cmp,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(o),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(o),yes,W.Trap{}))

def choice(c: Bool,+o: Cmp,tail: Bool,q: Cmp,held: W.Flow,ended: W.Flow,next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,c,held,load(o,Bool.pick(W.Flow,Bool.not(tail),load(o,load(q,next)),ended)))

def onward(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,ls: W.Locals) -> W.Locals:
  +p = T.owner(a,xs)
  W.SetAt{9n,W.Long{M.after(xs,zs,j)},moved(p,M.tail(zs,j),ls)}

def answer(+b: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+c: Bool,
           +j: Nat,+ls: W.Locals,+m: Nat) ->
  {G.path(resumed(b,W.Run{known(T.owner(a,xs),j,D.cell(ys,j,0n),ls),W.Push{W.Flag{c},W.EmptyStack{}},C.state(zs)},m)) ==
   choice(c,Nat.cmp(j,S.rows(T.initial(a))),Cmp.is_lt(Z.compare(M.tail(zs,j),0n)),Nat.cmp(M.tail(zs,j),S.rows(xs)),
     W.Jump{2n,W.SetAt{2n,W.Flag{False{}},known(T.owner(a,xs),j,D.cell(ys,j,0n),ls)},C.state(zs)},
     W.Jump{2n,W.SetAt{2n,W.Flag{False{}},tested(T.owner(a,xs),known(T.owner(a,xs),j,D.cell(ys,j,0n),ls))},C.state(zs)},
     W.Jump{0n,onward(a,xs,zs,j,known(T.owner(a,xs),j,D.cell(ys,j,0n),ls)),C.state(zs)}) : W.Flow}:
  match a:
    case T.At{r,d,h,e,g,us}: {==}

# The value once the loop is over.
def closed(+n: Nat,+b: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,+key: Nat,+record: S.Value) -> S.Value:
  O.value(W.rounds(n,O.ops(b),f,m),m,limit,budget,key,record)

def tables(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

# Three ways to find out that the current type is not a record.
type Exit is Data:
  Below{}
  Above{}
  Other{kind: Nat}

def at(e: Exit,+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  match e:
    case Below{}: below(p,j,ls)
    case Above{}: above(p,j,ls)
    case Other{k}: known(p,j,k,ls)

def finished(+n: Nat,+b: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+e: Exit,+ls: W.Locals,
             +m: Nat,+limit: Nat,+budget: Nat) ->
  {closed(n,b,W.Jump{1n,at(e,T.owner(a,xs),j,ls),C.state(ys)},m,limit,budget,5n,tables(xs,T.initial(a))) ==
   L.table(S.rows(T.initial(a)),xs,ys,j) : S.Value}:
  match n a e:
    case 0n T.At{r,d,h,o,g,zs} Below{}: {==}
    case 0n T.At{r,d,h,o,g,zs} Above{}: {==}
    case 0n T.At{r,d,h,o,g,zs} Other{k2}: {==}
    case 1n+k T.At{r,d,h,o,g,zs} Below{}: {==}
    case 1n+k T.At{r,d,h,o,g,zs} Above{}: {==}
    case 1n+k T.At{r,d,h,o,g,zs} Other{k2}: {==}

# An unboxed record or a missing tail ends the walk with the answer no.
def halted(tail: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,ls: W.Locals) -> W.Locals:
  +p = T.owner(a,xs)
  +r = known(p,j,k,ls)
  W.SetAt{2n,W.Flag{False{}},Bool.pick(W.Locals,tail,tested(p,r),r)}

def stopped(+n: Nat,+b: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+tail: Bool,
            +ls: W.Locals,+m: Nat,+limit: Nat,+budget: Nat) ->
  {closed(n,b,W.Jump{2n,halted(tail,a,xs,j,k,ls),C.state(ys)},m,limit,budget,5n,tables(xs,T.initial(a))) == M.no(xs,ys) : S.Value}:
  match n a tail:
    case 0n T.At{r,d,h,o,g,zs} True{}: {==}
    case 0n T.At{r,d,h,o,g,zs} False{}: {==}
    case 1n+q T.At{r,d,h,o,g,zs} True{}: {==}
    case 1n+q T.At{r,d,h,o,g,zs} False{}: {==}
