import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./ImageFrame.bend as Y
import ./ImageTypeReady.bend as E
import ./ImageTypeChild.bend as Child
import ./SizeStores.bend as Store
import ./ImageTypeGuard.bend as Guard
import ./ImageTypeSearch.bend as Search

def tail(first: W.Code,child: W.Code) -> W.Code:
  A.after(1n,C.fields(first,child))

def run(first: W.Code,child: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> L.View:
  L.look(W.leave(W.exec(tail(first,child),R.start(ls,ys),m)))

def active(first: W.Code,+child: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> L.View:
  L.look(Search.tested(child,W.exec(C.size(first),R.start(ls,ys),m),m))

def skip(child: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> L.View:
  L.look(Search.tested(child,Y.answer(ys,ls,Some{False{}}),m))

def other(first: W.Code,child: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> L.View:
  +f = Store.get(W.Step{W.Const64{9n},W.Step{W.Eq64{},W.End{}}},ls,ys,v,m)
  L.look(W.leave(W.exec(C.check(first,child),W.leave(f),m)))

def select(+first: W.Code,+child: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
           +k: Nat,+m: Nat,+tag: {W.get(ls,9n) == W.Long{k} : W.Slot}) ->
  {run(first,child,ls,ys,m) ==
   Bool.pick(L.View,Nat.is_eq(k,8n),active(first,child,ls,ys,m),
     Bool.pick(L.View,Nat.is_eq(k,9n),active(first,child,ls,ys,m),skip(child,ls,ys,m))) : L.View}:
  +test = Nat.is_eq(k,8n)
  +yes = active(first,child,ls,ys,m)
  +no = Bool.pick(L.View,Nat.is_eq(k,9n),yes,skip(child,ls,ys,m))
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{k},tag) :
    {L.look(W.leave(Store.get(A.after(1n,tail(first,child)),ls,ys,_,m))) == Bool.pick(L.View,test,yes,no) : L.View}
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{k},tag) :
    {Bool.pick(L.View,test,yes,other(first,child,ls,ys,m,_)) == Bool.pick(L.View,test,yes,no) : L.View}
  {==}

def choose(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+eight: Bool,+nine: Bool,
           +yes: L.View,+no: L.View,+out: X.Reply,+fallback: X.Reply,
           first: E.Pending(a,xs,i,yes,out),second: E.Pending(a,xs,i,no,fallback)) ->
  E.Pending(a,xs,i,Bool.pick(L.View,eight,yes,Bool.pick(L.View,nine,yes,no)),
    Bool.pick(X.Reply,Bool.or(eight,nine),out,fallback)):
  match eight nine:
    case True{} _: first
    case False{} True{}: first
    case False{} False{}: second

def result(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ls: W.Locals,+m: Nat,+k: Nat,+r: D.Reply,
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +tag: {W.get(ls,9n) == W.Long{k} : W.Slot},count: H.Held(H.Count{},S.rows(R.initial(a)),r),
           size: {F.path(W.exec(C.size(first),R.start(ls,ys),m)) == Child.grade(ls,r) : W.Flow},
           ok: Guard.SearchOk(a,xs,i,ls,m,child),
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  E.Pending(a,xs,i,run(first,child,ls,ys,m),
    Bool.pick(X.Reply,Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),
      X.after(xs,i,Nat.is_eq(k,9n),r),X.write(ys,i,Some{False{}}))):
  +en = Nat.is_eq(k,9n)
  +test = Nat.is_eq(k,8n)
  +x = active(first,child,ls,ys,m)
  +y = skip(child,ls,ys,m)
  +u = X.after(xs,i,en,r)
  +v = X.write(ys,i,Some{False{}})
  E.chosen(a,xs,i,run(first,child,ls,ys,m),Bool.pick(X.Reply,Bool.or(test,en),u,v),
    Bool.pick(L.View,test,x,Bool.pick(L.View,en,x,y)),select(first,child,ls,ys,k,m,tag),
    choose(a,xs,i,test,en,x,y,u,v,
      Guard.classify(first,child,a,xs,ys,i,ls,m,k,r,rec,key,tag,count,size,ok),
      E.result(a,xs,ys,i,ls,Some{False{}},m,rec,key,length)))
