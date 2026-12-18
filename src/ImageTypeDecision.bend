import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./SizeGraph.bend as G
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./LayoutChildren.bend as Q
import ./ImageTypeReady.bend as E
import ./ImageTypeChild.bend as Child
import ./SizeStores.bend as Store
import ./ImageTypeGuard.bend as Guard
import ./ImageTypeBranch.bend as Branch
import ./ImageTypeArray.bend as Array

def code(first: W.Code,child: W.Code) -> W.Code:
  W.Block{C.fields(first,child),W.End{}}

def run(first: W.Code,child: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(code(first,child),R.start(ls,ys),m)

def load(+first: W.Code,+child: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,
         +k: Nat,tag: {W.get(ls,9n) == W.Long{k} : W.Slot}) ->
  {L.look(run(first,child,ls,ys,m)) ==
    Bool.pick(L.View,Nat.is_ne(k,5n),Branch.run(first,child,ls,ys,m),Array.array(first,child,ls,ys,m)) : L.View}:
  +goal = Bool.pick(L.View,Nat.is_ne(k,5n),Branch.run(first,child,ls,ys,m),Array.array(first,child,ls,ys,m))
  +entry = W.leave(W.exec(C.fields(first,child),R.start(ls,ys),m))
  %Equal.sym(W.Flow,W.exec(W.End{},entry,m),entry,F.end_in(entry,m,W.scratch())) :
    {L.look(_) == goal : L.View}
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{k},tag) :
    {L.look(Array.advance(first,child,Store.get(A.after(1n,A.body(C.decision())),ls,ys,_,m),m)) == goal : L.View}
  {==}

def choose(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+array: Bool,+x: L.View,+y: L.View,
           +u: X.Reply,+v: X.Reply,yes: E.Pending(a,xs,i,x,u),no: E.Pending(a,xs,i,y,v)) ->
  E.Pending(a,xs,i,Bool.pick(L.View,Bool.not(array),y,x),Bool.pick(X.Reply,array,u,v)):
  match array:
    case True{}: yes
    case False{}: no

def kind(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),0n)

def miss(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,m: Nat) -> X.Reply:
  +ys = R.initial(a)
  X.miss(xs,ys,i,S.Modulo{m},S.row_at(ys,i))

def result(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,
           +ls: W.Locals,+m: Nat,+rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +tag: {W.get(ls,9n) == W.Long{kind(R.initial(a),i)} : W.Slot},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           size: {F.path(W.exec(C.size(first),R.start(ls,R.initial(a)),m)) ==
             Child.grade(ls,X.classify(xs,R.initial(a),i,S.Modulo{m})) : W.Flow},
           ok: Guard.SearchOk(a,xs,i,ls,m,child)) ->
  E.Pending(a,xs,i,L.look(run(first,child,ls,R.initial(a),m)),miss(a,xs,i,m)):
  +ys = R.initial(a)
  +k = kind(ys,i)
  +p : S.Policy = S.Modulo{m}
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +r = X.classify(xs,ys,i,p)
  +x = Array.array(first,child,ls,ys,m)
  +y = Branch.run(first,child,ls,ys,m)
  +u = X.write(ys,i,Some{Array.open(ys,i)})
  +v = Bool.pick(X.Reply,Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),
    X.after(xs,i,Nat.is_eq(k,9n),r),X.write(ys,i,Some{False{}}))
  E.chosen(a,xs,i,L.look(run(first,child,ls,ys,m)),miss(a,xs,i,m),
    Bool.pick(L.View,Nat.is_ne(k,5n),y,x),load(first,child,ls,ys,m,k,tag),
    choose(a,xs,i,Nat.is_eq(k,5n),x,y,u,v,Array.result(first,child,a,xs,i,ls,m,rec,key,inside),
      Branch.result(first,child,a,xs,i,ls,m,k,r,rec,key,tag,G.holds(G.Run{s,p,D.At{i},D.Class0{}},xs,ys,H.Count{},{==}),size,ok)))

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             tag: {W.get(ls,9n) == W.Long{kind(R.initial(a),i)} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  E.Pending(a,xs,i,L.look(run(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    U.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),ls,R.initial(a),m)),miss(a,xs,i,m)):
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +first = V.linked(d,n)
  +child = U.linked(d,n)
  +r = X.classify(xs,ys,i,S.Modulo{m})
  result(first,child,a,xs,i,ls,m,rec,key,tag,inside,
    Child.size_call(first,a,xs,ys,i,ls,m,r,rec,key,Q.size(a,xs,ys,i,ls,m,d,n,{==})),
    +zs => +count => Child.image_call(child,a,xs,zs,i,ls,m,S.rows(ys),rec,key,count,Q.image(a,xs,zs,i,ls,m,d,n,count)))
