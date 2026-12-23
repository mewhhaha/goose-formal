import Base
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageHead.bend as H
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The declaration of the tail field, then the type of that field. The
# node keeps it in 32 bits and the program extends its sign.
def named(+p: W.Slot,t: Nat,x: Nat,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  +l = T.links(p)
  W.SetAt{3n,W.Full32{x},W.SetAt{8n,T.table(l),W.SetAt{3n,l,W.SetAt{7n,W.Long{t},W.SetAt{7n,T.table(h),W.SetAt{3n,h,ls}}}}}}

def asked(p: W.Slot,t: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Flag{False{}},W.SetAt{7n,W.Long{t},W.SetAt{4n,p,ls}}}

# Three ways out of the kind test of the tail type.
type Sort is Data:
  Below{}
  Above{}
  Other{}

def sorted(q: Sort,+p: W.Slot,+t: Nat,k: Nat,ls: W.Locals) -> W.Locals:
  match q:
    case Below{}: W.SetAt{10n,W.Long{0n},asked(p,t,ls)}
    case Above{}: W.SetAt{10n,W.Long{0n},W.SetAt{6n,E.types(p),asked(p,t,ls)}}
    case Other{}: W.SetAt{10n,W.Long{k},W.SetAt{8n,T.table(E.types(p)),W.SetAt{4n,E.types(p),W.SetAt{6n,E.types(p),asked(p,t,ls)}}}}

def fetched(+p: W.Slot,t: Nat,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  W.SetAt{8n,W.Long{t},W.SetAt{7n,T.table(h),W.SetAt{4n,h,ls}}}

def set(+s: W.Code,+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat) -> W.Flow:
  W.exec(s,C.start(W.SetAt{0n,p,W.SetAt{1n,W.Long{j},W.SetAt{2n,W.Long{2n},W.SetAt{3n,W.Flag{v},T.policy(f)}}}},ys),m)

def back(f: W.Flow,+m: Nat) -> W.Flow:
  W.leave(W.exec(A.after(61n,O.settling()),f,m))

# A variable array counts once, a limited one after two more reads.
def grows(+o: Cmp,one: Bool,two: Bool,yes: W.Flow,limited: W.Flow,no: W.Flow) -> W.Flow:
  H.load(o,Bool.pick(W.Flow,one,yes,Bool.pick(W.Flow,Cmp.is_lt(o),Bool.pick(W.Flow,two,
    Bool.pick(W.Flow,Cmp.is_lt(o),limited,W.Trap{}),no),W.Trap{})))

def kinds(negative: Bool,past: Bool,inside: Bool,array: Bool,below: W.Flow,above: W.Flow,yes: W.Flow,no: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,negative,below,Bool.pick(W.Flow,Bool.not(past),
    Bool.pick(W.Flow,inside,Bool.pick(W.Flow,Bool.not(array),no,yes),W.Trap{}),above))

# The registers when the kind of the tail type is known.
def base(root: Bool,+a: T.Site,+q: L.Miss,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool) -> W.Locals:
  +p = T.owner(a,xs)
  +n = M.tail(ys,j)
  named(p,n,D.cell(xs,n,10n),L.after(q,p,ys,j,H.open(root,p,j,k,f)))

def one(+root: Bool,+a: T.Site,+q: L.Miss,+w: Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool) -> W.Locals:
  +t = M.after(xs,ys,j)
  sorted(w,T.owner(a,xs),t,D.cell(ys,t,0n),base(root,a,q,xs,ys,j,k,f))

def sorting(+s: W.Code,+root: Bool,+a: T.Site,+q: L.Miss,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.array(s),C.start(L.after(q,T.owner(a,xs),ys,j,H.open(root,T.owner(a,xs),j,k,f)),ys),m)) ==
   H.load(Nat.cmp(j,S.rows(T.initial(a))),H.load(Nat.cmp(M.tail(ys,j),S.rows(xs)),
     kinds(Cmp.is_lt(Z.compare(M.after(xs,ys,j),0n)),Cmp.is_ge(Z.compare(M.after(xs,ys,j),S.rows(T.initial(a)))),
       Nat.is_lt(M.after(xs,ys,j),S.rows(T.initial(a))),Nat.is_eq(D.cell(ys,M.after(xs,ys,j),0n),5n),
       C.start(one(root,a,q,Below{},xs,ys,j,k,f),ys),C.start(one(root,a,q,Above{},xs,ys,j,k,f),ys),
       grows(Nat.cmp(M.after(xs,ys,j),S.rows(T.initial(a))),Nat.is_eq(D.cell(ys,M.after(xs,ys,j),9n),1n),Nat.is_eq(D.cell(ys,M.after(xs,ys,j),9n),2n),
         G.path(back(W.resume(set(s,T.owner(a,xs),ys,j,f,True{},m),
           fetched(T.owner(a,xs),M.after(xs,ys,j),one(root,a,q,Other{},xs,ys,j,k,f))),m)),
         G.path(back(W.resume(set(s,T.owner(a,xs),ys,j,f,Cmp.is_lt(Z.compare(D.cell(ys,M.after(xs,ys,j),2n),0n)),m),
           fetched(T.owner(a,xs),M.after(xs,ys,j),fetched(T.owner(a,xs),M.after(xs,ys,j),fetched(T.owner(a,xs),M.after(xs,ys,j),
             one(root,a,q,Other{},xs,ys,j,k,f))))),m)),
         G.path(back(W.resume(set(s,T.owner(a,xs),ys,j,f,False{},m),
           fetched(T.owner(a,xs),M.after(xs,ys,j),fetched(T.owner(a,xs),M.after(xs,ys,j),
             one(root,a,q,Other{},xs,ys,j,k,f)))),m))),
       C.start(one(root,a,q,Other{},xs,ys,j,k,f),ys)))) : W.Flow}:
  match root a q:
    case True{} T.At{r,d,h,e,g,zs} L.Kept{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Blank{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Foreign{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Kept{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Blank{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Foreign{}: {==}
