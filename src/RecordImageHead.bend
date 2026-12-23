import Base
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./RecordImageCode.bend as O
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# A linked call stores its arguments in the opposite order to the entry.
def args(root: Bool,+p: W.Slot,+j: Nat,f: Bool) -> W.Locals:
  match root:
    case True{}: W.SetAt{1n,W.Long{j},W.SetAt{0n,p,T.policy(f)}}
    case False{}: E.params(p,j,f)

def round(+b: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(W.Block{O.head(b),W.End{}},C.start(ls,ys),m)

# The kind test copies its arguments, and saves the empty alias list.
def asked(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},W.SetAt{11n,W.Long{j},W.SetAt{3n,p,ls}}}

def below(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{0n},asked(p,j,ls)}

def above(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{0n},W.SetAt{5n,E.types(p),asked(p,j,ls)}}

def known(+p: W.Slot,+j: Nat,k: Nat,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  W.SetAt{7n,W.Long{k},W.SetAt{12n,T.table(h),W.SetAt{3n,h,W.SetAt{5n,h,asked(p,j,ls)}}}}

# The answer no, on its way out of the body.
def no(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,W.SetAt{2n,W.Flag{False{}},ls},C.state(ys)}

def tests(early: Bool,negative: Bool,past: Bool,inside: Bool,record: Bool,first: W.Flow,below: W.Flow,above: W.Flow,yes: W.Flow,other: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,early,first,Bool.pick(W.Flow,negative,below,Bool.pick(W.Flow,Bool.not(past),
    Bool.pick(W.Flow,inside,Bool.pick(W.Flow,Bool.not(record),other,yes),W.Trap{}),above)))

def called(+b: W.Code,+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat) -> W.Flow:
  W.exec(b,C.start(E.params(p,j,f),ys),m)

def resumed(f: W.Flow,+m: Nat) -> W.Flow:
  W.leave(W.exec(A.after(5n,O.early()),W.leave(W.exec(W.End{},f,m)),m))

def visit(+b: W.Code,+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat) ->
  {G.path(round(b,args(root,T.owner(a,xs),j,f),ys,m)) ==
   tests(D.early(j),Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,S.rows(T.initial(a)))),Nat.is_lt(j,S.rows(T.initial(a))),
     Nat.is_eq(D.cell(ys,j,0n),8n),no(args(root,T.owner(a,xs),j,f),ys),no(below(T.owner(a,xs),j,args(root,T.owner(a,xs),j,f)),ys),
     no(above(T.owner(a,xs),j,args(root,T.owner(a,xs),j,f)),ys),
     G.path(resumed(W.resume(called(b,T.owner(a,xs),ys,j,f,m),known(T.owner(a,xs),j,D.cell(ys,j,0n),args(root,T.owner(a,xs),j,f))),m)),
     no(known(T.owner(a,xs),j,D.cell(ys,j,0n),args(root,T.owner(a,xs),j,f)),ys)) : W.Flow}:
  match root a:
    case True{} T.At{r,d,h,e,g,zs}: {==}
    case False{} T.At{r,d,h,e,g,zs}: {==}

# The byte-record answer, then the tail of the record in the current
# type table. The registers it leaves do not depend on the answer.
def tested(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  W.SetAt{7n,T.table(h),W.SetAt{3n,h,ls}}

# The registers when neither the record test nor the tail settled it.
def open(root: Bool,+p: W.Slot,+j: Nat,k: Nat,f: Bool) -> W.Locals:
  tested(p,known(p,j,k,args(root,p,j,f)))

def load(+o: Cmp,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(o),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(o),yes,W.Trap{}))

def choice(c: Bool,o: Cmp,tail: Bool,held: W.Flow,next: W.Flow,ended: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,c,held,load(o,Bool.pick(W.Flow,Bool.not(tail),next,ended)))

def answer(+root: Bool,+a: T.Site,+c: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
           +j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(resumed(W.Run{known(T.owner(a,xs),j,k,args(root,T.owner(a,xs),j,f)),W.Push{W.Flag{c},W.EmptyStack{}},C.state(zs)},m)) ==
   choice(c,Nat.cmp(j,S.rows(T.initial(a))),Cmp.is_lt(Z.compare(M.tail(zs,j),0n)),no(known(T.owner(a,xs),j,k,args(root,T.owner(a,xs),j,f)),zs),
     C.start(open(root,T.owner(a,xs),j,k,f),zs),no(open(root,T.owner(a,xs),j,k,f),zs)) : W.Flow}:
  match root a c:
    case True{} T.At{r,d,h,e,g,us} True{}: {==}
    case True{} T.At{r,d,h,e,g,us} False{}: {==}
    case False{} T.At{r,d,h,e,g,us} True{}: {==}
    case False{} T.At{r,d,h,e,g,us} False{}: {==}
