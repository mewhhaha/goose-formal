import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./SizeClass.bend as D
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./ImageFrame.bend as Y
import ./ImageTypeReady.bend as E
import ./ImageTypeChild.bend as Child
import ./ImageTypeSearch.bend as Search

def SearchOk(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,child: W.Code) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {F.path(W.exec(C.image(child),R.start(ls,ys),m)) == Y.answer(ys,ls,I.result(xs,ys,i)) : W.Flow}

def done(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+k: Nat,+r: D.Reply,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         tag: {W.get(ls,9n) == W.Long{k} : W.Slot},count: H.Held(H.Count{},S.rows(R.initial(a)),r),
         ok: SearchOk(a,xs,i,ls,m,child)) ->
  E.Pending(a,xs,i,L.look(Search.tested(child,Child.grade(ls,r),m)),X.after(xs,i,Nat.is_eq(k,9n),r)):
  match r:
    case D.Failed{}: (X.Failed{},{==},Unit{},{==})
    case D.Sized{+c,+ys}:
      +count : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = count
      +b = Nat.is_eq(D.size(c),1n)
      +en = Nat.is_eq(k,9n)
      +v = I.result(xs,ys,i)
      +w = I.pick(en,Some{True{}},v)
      +out = I.pick(b,w,Some{False{}})
      E.chosen(a,xs,i,L.look(Search.tested(child,Y.answer(ys,ls,Some{b}),m)),X.write(ys,i,out),
        L.look(E.post(Y.answer(ys,ls,out),m)),
        Search.pick(child,ys,ls,m,b,w,Search.reached(child,ys,ls,k,m,v,tag,ok(ys,count))),
        E.result(a,xs,ys,i,ls,out,m,rec,key,count))

def classify(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,
             +ls: W.Locals,+m: Nat,+k: Nat,+r: D.Reply,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             tag: {W.get(ls,9n) == W.Long{k} : W.Slot},count: H.Held(H.Count{},S.rows(R.initial(a)),r),
             size: {F.path(W.exec(C.size(first),R.start(ls,R.initial(a)),m)) == Child.grade(ls,r) : W.Flow},
             ok: SearchOk(a,xs,i,ls,m,child)) ->
  E.Pending(a,xs,i,L.look(Search.tested(child,W.exec(C.size(first),R.start(ls,R.initial(a)),m),m)),
    X.after(xs,i,Nat.is_eq(k,9n),r)):
  +f = W.exec(C.size(first),R.start(ls,R.initial(a)),m)
  +g = Child.grade(ls,r)
  E.chosen(a,xs,i,L.look(Search.tested(child,f,m)),X.after(xs,i,Nat.is_eq(k,9n),r),L.look(Search.tested(child,g,m)),
    E.leave(C.test(child),f,g,m,size),done(child,a,xs,i,ls,m,k,r,rec,key,tag,count,ok))
