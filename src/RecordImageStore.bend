import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./RecordImageArray.bend as R
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageHead.bend as H
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The arguments of the cache write wait on the stack for the answer.
def held(ls: W.Locals,p: W.Slot,ys: List<&2,List<&2,Nat>>,j: Nat,v: Bool) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{v},W.Push{W.Long{2n},W.Push{W.Long{j},W.Push{p,W.EmptyStack{}}}}},C.state(ys)}

def enums(negative: Bool,past: Bool,+o: Cmp,nine: Bool,+no: W.Flow,yes: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,negative,no,Bool.pick(W.Flow,Bool.not(past),
    Bool.pick(W.Flow,Cmp.is_lt(o),Bool.pick(W.Flow,nine,H.load(o,yes),no),W.Trap{}),no))

def boxed(ys: List<&2,List<&2,Nat>>,t: Nat) -> Bool:
  Bool.not(Nat.is_eq(B.single(31n,D.cell(ys,t,5n)),0n))

def imaging(+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.image(),C.start(R.one(root,a,q,w,xs,ys,j,k,f),ys),m)) ==
   enums(Cmp.is_lt(Z.compare(M.after(xs,ys,j),0n)),Cmp.is_ge(Z.compare(M.after(xs,ys,j),S.rows(T.initial(a)))),
     Nat.cmp(M.after(xs,ys,j),S.rows(T.initial(a))),Nat.is_eq(D.cell(ys,M.after(xs,ys,j),0n),9n),
     held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),ys,j,False{}),
     held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),ys,j,boxed(ys,M.after(xs,ys,j)))) : W.Flow}:
  match root a q w:
    case True{} T.At{r,d,h,e,g,zs} L.Kept{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Kept{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Kept{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Blank{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Blank{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Blank{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Kept{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Kept{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Kept{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Blank{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Blank{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Blank{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,zs} L.Foreign{} R.Other{}: {==}

# The question about the tail type, asked with the current type table.
def called(+c: W.Code,p: W.Slot,ys: List<&2,List<&2,Nat>>,t: Nat,f: Bool,m: Nat) -> W.Flow:
  W.exec(c,C.start(E.params(p,t,f),ys),m)

def waiting(p: W.Slot,j: Nat) -> W.Stack:
  W.Push{W.Long{2n},W.Push{W.Long{j},W.Push{p,W.EmptyStack{}}}}

def rejoined(p: W.Slot,j: Nat,f: W.Flow,m: Nat) -> W.Flow:
  W.leave(W.exec(W.End{},W.restore_paths(waiting(p,j),f),m))

def last(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(A.after(103n,O.main()),f,m)

def asking(+s: W.Code,+c: W.Code,+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +zs: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.storing(s,c),held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),zs,j,False{}),m)) ==
   G.path(W.exec(O.saving(s),rejoined(T.owner(a,xs),j,W.resume(called(c,T.owner(a,xs),zs,M.after(xs,ys,j),f,m),R.one(root,a,q,w,xs,ys,j,k,f)),m),m)) : W.Flow}:
  match root a q w:
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}

def known(+s: W.Code,+c: W.Code,+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +zs: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.storing(s,c),held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),zs,j,True{}),m)) ==
   G.path(last(W.resume(R.set(s,T.owner(a,xs),zs,j,f,True{},m),R.one(root,a,q,w,xs,ys,j,k,f)),m)) : W.Flow}:
  match root a q w:
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}

def putting(+s: W.Code,+v: Bool,+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +zs: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat) ->
  {G.path(W.exec(O.saving(s),held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),zs,j,v),m)) ==
   G.path(last(W.resume(R.set(s,T.owner(a,xs),zs,j,f,v,m),R.one(root,a,q,w,xs,ys,j,k,f)),m)) : W.Flow}:
  match root a q w:
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case True{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Kept{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Blank{} R.Other{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Below{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Above{}: {==}
    case False{} T.At{r,d,h,e,g,us} L.Foreign{} R.Other{}: {==}
