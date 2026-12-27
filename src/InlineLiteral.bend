import Base
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./Store.bend as Store
import ./Wasm.bend as W

# An append of a complete view, including the length check in memory.copy.
# The same helper also copies the decimal digits from an address in the frame.
type Call is Data:
  View{p: D.Site,ls: W.Locals,ptr: Nat,line: W.Slot,m: Nat,sp: W.Slot,
       xs: List<&2,Nat>,ys: List<&2,Nat>,cap: Nat,top: Nat,mem: W.Locals,addr: Nat,data: List<&2,Nat>}

def entered(ls: W.Locals,ptr: Nat,line: W.Slot,xs: List<&2,Nat>,cap: Nat,addr: Nat,+data: List<&2,Nat>) -> W.Locals:
  W.SetAt{0n,A.out(ptr,xs,cap),W.SetAt{1n,W.Pointer{addr,data},W.SetAt{2n,W.Offset{S.count(data)},W.SetAt{3n,line,W.shared(ls)}}}}

def send(body: W.Code,c: Call) -> W.Flow:
  match c:
    case View{p,+ls,ptr,line,m,sp,+xs,ys,+cap,top,mem,addr,data}:
      base = entered(ls,ptr,line,xs,cap,addr,data)
      input = T.run(base,A.complete(sp,xs,ys,cap,top,mem))
      W.resume(D.proceed(p,body,input,m,10n),ls)

def checked(+by: Nat,+k: Nat,+cap: Nat,f: W.Flow) -> W.Flow:
  +all = Nat.is_le(Nat.add(k,by),cap)
  A.bounds(Nat.is_le(by,cap),all,A.guard(Nat.is_eq(by,by),A.guard(Bool.and(Nat.is_eq(k,k),all),f)))

def written(c: Call) -> W.Flow:
  match c:
    case View{_,ls,_,_,_,sp,xs,+ys,+cap,top,mem,_,+data}:
      +k = S.count(ys)
      +n = S.count(data)
      checked(n,k,cap,T.run(ls,A.state(sp,xs,S.concat(ys,data),Nat.add(k,n),cap,top,mem)))

def Helper(body: W.Code) -> Type:
  @+c: Call -> {I.path(send(body,c)) == written(c) : W.Flow}

def accept(+by: Nat,+k: Nat,+cap: Nat,+f: W.Flow,fit: G.Le(Nat.add(k,by),cap)) ->
  {checked(by,k,cap,f) == f : W.Flow}:
  +all = Nat.is_le(Nat.add(k,by),cap)
  %Equal.sym(Bool,Nat.is_eq(by,by),True{},Seq.reflexive(by)) :
    {A.bounds(Nat.is_le(by,cap),all,A.guard(_,A.guard(Bool.and(Nat.is_eq(k,k),all),f))) == f : W.Flow}
  A.allowed(by,k,cap,f,C.twice(Nat.add(k,by),1n+cap,fit))

def append(+p: D.Site,+body: W.Code,+ls: W.Locals,+ptr: Nat,+line: W.Slot,+m: Nat,+sp: W.Slot,
           +xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,+mem: W.Locals,+addr: Nat,
           +data: List<&2,Nat>,proof: Helper(body),fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {I.path(send(body,View{p,ls,ptr,line,m,sp,xs,ys,cap,top,mem,addr,data})) ==
   T.run(ls,A.complete(sp,xs,S.concat(ys,data),cap,top,mem)) : W.Flow}:
  +c : Call = View{p,ls,ptr,line,m,sp,xs,ys,cap,top,mem,addr,data}
  +written = S.concat(ys,data)
  +k = S.count(ys)
  +n = S.count(data)
  +last = T.run(ls,A.state(sp,xs,written,Nat.add(k,n),cap,top,mem))
  %Equal.sym(Nat,S.count(written),Nat.add(k,n),Store.count(ys,data)) :
    {I.path(send(body,c)) == T.run(ls,A.state(sp,xs,written,_,cap,top,mem)) : W.Flow}
  Equal.trans(W.Flow,I.path(send(body,c)),checked(n,k,cap,last),last,proof(c),accept(n,k,cap,last,fit))
