import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeExit.bend as E
import ./ImageTypeRule.bend as X
import ./CodeJoin.bend as J
import ./GuardRule.bend as G
import ./GuardKind.bend as K
import ./GuardClassify.bend as Y
import ./GuardScanCode.bend as C
import ./GuardQualify.bend as Q
import ./GuardPending.bend as P
import ./GuardIteration.bend as B

def Pending(a: R.ABI,xs: List<&2,List<&2,Nat>>,i: Nat,v: L.View,out: X.Reply) -> Type:
  P.Pending(a,xs,i,v,out)

def chosen(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,same: {F.path(f) == g : W.Flow}) ->
  {P.view(code,f,m,n) == P.view(code,g,m,n) : L.View}:
  +u = W.limited(code,f,m,n)
  +v = W.limited(code,g,m,n)
  L.use(W.leave(u),W.leave(v),L.look(W.leave(v)),E.step(u,v,F.exec_at(code,f,m,n,g,same)),{==})

# Only the prefix is independent of the field traversal limit.
# Execute the entire suffix at the original bound, even after a jump.
def append(+child: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+g: W.Flow,
           bridge: {W.limited(Q.prefix(child),f,m,n) == W.exec(Q.prefix(child),f,m) : W.Flow},
           ok: {F.path(W.exec(Q.prefix(child),f,m)) == g : W.Flow}) ->
  {P.view(C.body(child,C.scan()),f,m,n) == P.view(C.scan(),g,m,n) : L.View}:
  +p = Q.prefix(child)
  +b = C.scan()
  +u = W.limited(p,f,m,n)
  +v = P.view(b,g,m,n)
  %Equal.sym(W.Flow,W.limited(C.body(child,b),f,m,n),W.limited(b,u,m,n),J.compose_at(J.prefix(p),b,f,m,n)) :
    {L.look(W.leave(_)) == v : L.View}
  %Equal.sym(W.Flow,u,W.exec(p,f,m),bridge) : {P.view(b,_,m,n) == v : L.View}
  chosen(b,W.exec(p,f,m),g,m,n,ok)

def stage(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+child: W.Code,+r: D.Reply,
          +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          zero: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,C.scan()),
          count: H.Held(H.Count{},S.rows(R.initial(a)),r),
          ok: {F.path(W.exec(C.check(child),R.start(K.ready(R.owner(a,xs),ls),ys),m)) ==
                Q.grade(K.ready(R.owner(a,xs),ls),r) : W.Flow},
          bridge: {W.limited(Q.prefix(child),R.start(ls,ys),m,1n+S.rows(xs)) ==
                   W.exec(Q.prefix(child),R.start(ls,ys),m) : W.Flow}) ->
  Pending(a,xs,i,P.view(C.body(child,C.scan()),R.start(ls,ys),m,1n+S.rows(xs)),
    Bool.pick(X.Reply,K.kind(ys,i),G.after(xs,i,r),G.write(ys,i,Some{False{}}))):
  +p = R.owner(a,xs)
  +f = R.start(ls,ys)
  +t = K.ready(p,ls)
  +k = K.kind(ys,i)
  +g = Q.route(p,xs,ys,i,t,r,k)
  +n : Nat = 1n+S.rows(xs)
  +out = Bool.pick(X.Reply,k,G.after(xs,i,r),G.write(ys,i,Some{False{}}))
  %Equal.sym(L.View,P.view(C.body(child,C.scan()),f,m,n),P.view(C.scan(),g,m,n),
    append(child,f,m,n,g,bridge,Q.execute(a,xs,ys,i,ls,m,child,r,owner,key,inside,ok))) :
    Pending(a,xs,i,_,out)
  P.route(a,xs,ys,i,t,C.scan(),m,r,k,owner,key,zero,inside,length,count,scan)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            zero: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,C.scan())) ->
  Pending(a,xs,i,P.view(C.body(Y.size(a,xs),C.scan()),R.start(ls,ys),m,1n+S.rows(xs)),
    G.miss(xs,ys,i,S.Modulo{m},S.row_at(ys,i))):
  stage(a,xs,ys,i,ls,m,Y.size(a,xs),Y.answer(xs,ys,i,m),owner,key,zero,inside,length,scan,
    (%length : H.Held(H.Count{},_,Y.answer(xs,ys,i,m)) Y.frame(xs,ys,i,m)),Y.classify(a,xs,ys,i,K.ready(R.owner(a,xs),ls),m,owner,key,length),
    C.bridge(1n+S.rows(R.initial(a)),1n+S.rows(xs),R.start(ls,ys),m,1n+S.rows(xs)))
