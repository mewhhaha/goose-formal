import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./Memo.bend as M
import ./RecordImageCode.bend as O
import ./RecordImageHead.bend as H
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The registers after the cache read. The three ways to miss leave
# different words in locals seven to nine.
def frame(+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+j: Nat,+bits: Nat,+known: W.Slot,ls: W.Locals) -> W.Locals:
  +h = E.types(p)
  read : W.Locals = W.SetAt{11n,W.Long{D.cell(ys,j,23n)},W.SetAt{11n,T.table(h),W.SetAt{3n,h,W.SetAt{5n,W.Flag{False{}},
    W.SetAt{4n,W.Flag{False{}},W.SetAt{7n,W.Long{j},W.SetAt{3n,p,ls}}}}}}}
  W.SetAt{7n,known,W.SetAt{8n,known,W.SetAt{7n,W.Long{bits},W.SetAt{9n,W.Long{bits},read}}}}

# What the cache read found: a word it could decode, a word that says
# nothing, or the word of another row.
type Miss is Data:
  Kept{}
  Blank{}
  Foreign{}

def bits(ys: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  M.extract(D.cell(ys,j,23n),4n)

def value(ys: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  S.signed_shift(bits(ys,j),1n)

def after(q: Miss,+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+j: Nat,ls: W.Locals) -> W.Locals:
  match q:
    case Kept{}: frame(p,ys,j,bits(ys,j),W.Long{value(ys,j)},ls)
    case Blank{}: frame(p,ys,j,bits(ys,j),W.Limit{True{},0n},ls)
    case Foreign{}: frame(p,ys,j,0n,W.Limit{True{},0n},ls)

def found(+o: Cmp,same: Bool,empty: Bool,none: Bool,x: W.Flow,y: W.Flow,z: W.Flow,hit: W.Flow) -> W.Flow:
  H.load(o,Bool.pick(W.Flow,same,Bool.pick(W.Flow,Bool.not(empty),Bool.pick(W.Flow,none,x,hit),y),z))

def held(v: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,W.SetAt{2n,W.Flag{Nat.is_eq(v,1n)},ls},C.state(ys)}

def reading(+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.cache(),C.start(H.open(root,T.owner(a,xs),j,k,f),ys),m)) ==
   found(Nat.cmp(j,S.rows(T.initial(a))),Nat.is_eq(S.signed_shift(D.cell(ys,j,23n),16n),S.sum(64n,j,1n)),
     Nat.is_eq(B.masked(64n,bits(ys,j),1n),0n),Cmp.is_lt(Z.compare(value(ys,j),0n)),
     C.start(after(Kept{},T.owner(a,xs),ys,j,H.open(root,T.owner(a,xs),j,k,f)),ys),
     C.start(after(Blank{},T.owner(a,xs),ys,j,H.open(root,T.owner(a,xs),j,k,f)),ys),
     C.start(after(Foreign{},T.owner(a,xs),ys,j,H.open(root,T.owner(a,xs),j,k,f)),ys),
     held(value(ys,j),after(Kept{},T.owner(a,xs),ys,j,H.open(root,T.owner(a,xs),j,k,f)),ys)) : W.Flow}:
  match root a:
    case True{} T.At{r,d,h,e,g,zs}: {==}
    case False{} T.At{r,d,h,e,g,zs}: {==}
