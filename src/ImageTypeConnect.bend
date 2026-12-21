import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeLive.bend as L
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./ImageTypeReady.bend as E
import ./ImageTypePublish.bend as Pub
import ./ImageTypeDecision.bend as Decide
import ./ImageTypeKind.bend as Kind

def tail(first: W.Code,child: W.Code) -> W.Code:
  A.after(11n,C.body(first,child))

def finish(first: W.Code,child: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  R.finish(Pub.leave(W.exec(tail(first,child),f,m),m))

def decision(first: W.Code,child: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(Decide.code(first,child),W.exec(Kind.body(),f,m),m)

def compose(+first: W.Code,+child: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(tail(first,child),f,m) == W.exec(Pub.tail(),decision(first,child,f,m),m) : W.Flow}:
  +item : J.Item = J.EnterBlock{C.fields(first,child)}
  +next = J.first(item,Pub.tail())
  +g = W.exec(Kind.body(),f,m)
  Equal.trans(W.Flow,W.exec(tail(first,child),f,m),W.exec(next,g,m),W.exec(Pub.tail(),decision(first,child,f,m),m),
    J.compose(J.prefix(Kind.body()),next,f,m),J.single(item,Pub.tail(),g,m))

def continue(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +f: W.Flow,+m: Nat,+g: W.Flow,
             same: {F.path(W.exec(Kind.body(),f,m)) == g : W.Flow},
             ok: E.Pending(a,xs,i,L.look(W.exec(Decide.code(first,child),g,m)),Decide.miss(xs,ys,i,m))) ->
  {finish(first,child,f,m) == Pub.end(Decide.miss(xs,ys,i,m)) : W.Flow}:
  +out = Decide.miss(xs,ys,i,m)
  +op = Decide.code(first,child)
  +u = decision(first,child,f,m)
  +v = W.exec(op,g,m)
  %Equal.sym(W.Flow,W.exec(tail(first,child),f,m),W.exec(Pub.tail(),u,m),compose(first,child,f,m)) :
    {R.finish(Pub.leave(_,m)) == Pub.end(out) : W.Flow}
  E.emit(a,xs,i,u,m,out,E.chosen(a,xs,i,L.look(u),out,L.look(v),E.view(u,v,
    F.exec(op,W.exec(Kind.body(),f,m),m,g,same)),ok))

def miss(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,
         ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f),
         out: {X.outside(i,R.initial(a)) == False{} : Bool},+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {finish(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),U.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),f,m) ==
    Pub.end(Decide.miss(xs,ys,i,m)) : W.Flow}:
  (same,rec,key) = ok
  +ls = K.frame(f)
  +p = R.owner(a,xs)
  +rec : {W.get(ls,0n) == R.owner(a,xs) : W.Slot} = rec
  +key : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +base = Kind.ready(p,i,ls,Decide.kind(ys,i))
  +d : Nat = 1n+S.rows(R.initial(a))
  +n : Nat = 1n+S.rows(xs)
  +x = V.linked(d,n)
  +y = U.linked(d,n)
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
    {finish(x,y,_,m) == Pub.end(Decide.miss(xs,ys,i,m)) : W.Flow}
  continue(x,y,a,xs,ys,i,R.start(ls,ys),m,R.start(base,ys),
    Kind.simulate(a,xs,ys,i,ls,m,rec,key,out,inside),Decide.simulate(a,xs,ys,i,base,m,rec,key,{==},inside,length))
