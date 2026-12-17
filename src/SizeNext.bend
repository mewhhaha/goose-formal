import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./CodeJoin.bend as J
import ./SizeCursor.bend as U
import ./CallPath.bend as P
import ./SizeLoop.bend as O

import ./SizeGate.bend as E
import ./SizeStep.bend as T

# The loop retained two labels. This expression also retains their
# original empty tails, even when the last instruction creates a fork.
def close(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)

def read(f: W.Flow,m: Nat) -> L.View:
  L.look(close(f,m))

def use(+f: W.Flow,+g: W.Flow,+m: Nat,+v: L.View,
        eq: {F.path(f) == F.path(g) : W.Flow},end: {read(g,m) == v : L.View}) ->
  {read(f,m) == v : L.View}:
  +x = W.exec(W.End{},W.leave(f),m)
  +y = W.exec(W.End{},W.leave(g),m)
  L.use(close(f,m),close(g,m),v,
    P.block(W.End{},x,y,m,P.block(W.End{},f,g,m,eq)),end)

def join(+child: W.Code,+tail: W.Code,+p: W.Slot,+j: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {E.tested(child,tail,p,j,ls,ys,m) == W.exec(tail,T.run(child,p,j,ls,ys,m),m) : W.Flow}:
  +base = E.ready(p,ls,j)
  +f = W.leave(W.exec(E.call(child),R.start(base,ys),m))
  J.compose(J.prefix(T.hop()),tail,f,m)

def length(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           +acc: D.Class,+m: Nat,ok: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  H.Held(H.Count{},S.rows(R.initial(a)),T.change(s,xs,ys,j,acc,m)):
  +q : H.Probe = H.Count{}
  +k : D.Cursor = D.At{D.wide(S.row_at(xs,j),10n)}
  +child = T.lookup(s,xs,ys,j,m)
  +skip : D.Reply = D.Sized{acc,ys}
  +b = D.active(S.row_at(xs,j))
  %ok : H.Held(q,_,T.change(s,xs,ys,j,acc,m))
  H.keep(q,S.rows(ys),b,D.join(acc,child),skip,
    H.join(q,S.rows(ys),acc,child,H.frame(s,q,S.Modulo{m},xs,ys,k,D.Class0{},{==})),{==})

def onward(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: D.Reply,+m: Nat) -> D.Reply:
  D.onward(r,row,+ys => +j => +level => D.run(t,S.Modulo{m},xs,ys,j,level))

def extract(+t: S.Schedule,+p: W.Slot,+i: Nat,+row: List<&2,Nat>,+ys: List<&2,List<&2,Nat>>,
            +c: D.Class,+f: W.Flow,+m: Nat,+v: L.View,
            entry: U.Holds(U.goal(p,W.Long{i},ys,D.At{D.wide(row,6n)},c),f),
            ih: {L.look(W.exec(O.loop(C.code(t)),f,m)) == v : L.View}) ->
  {read(W.exec(C.code(t),f,m),m) == v : L.View}:
  (same,r,k,j,x) = entry
  +eq : {f == R.start(L.frame(f),ys) : W.Flow} = same
  +base = R.start(L.frame(f),ys)
  %Equal.sym(W.Flow,f,base,eq) :
    {read(W.exec(C.code(t),_,m),m) == v : L.View}
  %eq : {L.look(W.exec(O.loop(C.code(t)),_,m)) == v : L.View}
  ih

def proceed(+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+i: Nat,+ls: W.Locals,
            +m: Nat,+f: W.Flow,+r: D.Reply,ih: O.Loop(t,a,xs,m),
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            ok: {U.look(f) == T.finish(ls,row,r) : U.Head},
            count: H.Held(H.Count{},S.rows(R.initial(a)),r)) ->
  {read(W.exec(C.code(t),f,m),m) == L.goal(R.owner(a,xs),i,onward(t,xs,row,r,m)) : L.View}:
  match r:
    case D.Failed{}:
      +op = C.code(t)
      +eq : {F.path(f) == W.Trap{} : W.Flow} = U.evidence(f,U.NoHead{},ok)
      use(W.exec(op,f,m),W.exec(op,W.Trap{},m),m,L.SizeStop{},F.exec(op,f,m,W.Trap{},eq),
        (%J.stop(op,m) : {read(_,m) == L.SizeStop{} : L.View} {==}))
    case D.Sized{+c,+ys}:
      +p = R.owner(a,xs)
      +g = F.path(f)
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +head = U.goal(p,W.Long{i},ys,j,c)
      +v = L.goal(p,i,D.run(t,S.Modulo{m},xs,ys,j,c))
      +entry : {U.look(f) == head : U.Head} =
        (%rec : {U.look(f) == U.goal(_,W.Long{i},ys,j,c) : U.Head}
         %key : {U.look(f) == U.goal(W.get(ls,0n),_,ys,j,c) : U.Head} ok)
      +loop = O.loop(C.code(t))
      +op = C.code(t)
      use(W.exec(op,f,m),W.exec(op,g,m),m,v,F.through(op,f,m),
        extract(t,p,i,row,ys,c,g,m,v,U.evidence(f,head,entry),
          L.use(W.exec(loop,g,m),W.exec(loop,f,m),v,
            Equal.sym(W.Flow,F.path(W.exec(loop,f,m)),F.path(W.exec(loop,g,m)),F.through(loop,f,m)),
            ih(ys,i,j,c,f,entry,count))))
