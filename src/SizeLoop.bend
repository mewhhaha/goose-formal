import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./CodeJoin.bend as J
import ./SizeDispatch.bend as G
import ./SizeExit.bend as X
import ./SizeConnect.bend as N
import ./SizeCursor.bend as U

def loop(code: W.Code) -> W.Code:
  W.Block{W.Block{code,W.End{}},W.End{}}

def last() -> W.Code:
  A.after(6n,C.fields())

def Loop(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+j: D.Cursor -> @+c: D.Class -> @+f: W.Flow ->
  @ok: {U.look(f) == U.goal(R.owner(a,xs),W.Long{i},ys,j,c) : U.Head} ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {L.look(W.exec(loop(C.code(s)),f,m)) ==
    L.goal(R.owner(a,xs),i,D.run(s,S.Modulo{m},xs,ys,j,c)) : L.View}

def join(+s: S.Schedule,+f: W.Flow,+m: Nat) ->
  {W.exec(N.rest(C.code(s)),f,m) ==
   W.exec(last(),W.exec(loop(C.code(s)),W.exec(U.start(),f,m),m),m) : W.Flow}:
  +p = J.prefix(U.start())
  +b : J.Item = J.EnterBlock{W.Block{C.code(s),W.End{}}}
  +t = J.first(b,last())
  +g = W.exec(U.start(),f,m)
  +end = W.exec(last(),W.exec(loop(C.code(s)),g,m),m)
  %Equal.sym(W.Flow,W.exec(J.emit(p,t),f,m),W.exec(t,g,m),J.compose(p,t,f,m)) :
    {_ == end : W.Flow}
  J.single(b,last(),g,m)

def connect(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,ih: Loop(s,a,xs,m)) ->
  N.Fields(s,a,xs,m):
  +ys => +i => +ls => rec => key => sign => inside => length =>
    +p = R.owner(a,xs)
    +f = R.start(G.layout(p,i,ls),ys)
    +g = U.init(a,xs,ys,i,ls,m)
    +j = U.first(xs,ys,i)
    +c = U.level(ys,i)
    +r = D.run(s,S.Modulo{m},xs,ys,j,c)
    +h = W.exec(loop(C.code(s)),g,m)
    +length : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = length
    held : H.Held(H.Count{},S.rows(R.initial(a)),r) =
      (%length : H.Held(H.Count{},_,r)
        H.frame(s,H.Count{},S.Modulo{m},xs,ys,j,c,{==}))
    %Equal.sym(W.Flow,W.exec(N.rest(C.code(s)),f,m),W.exec(last(),h,m),join(s,f,m)) :
      {L.look(G.leave(_)) == L.goal(p,i,D.override(xs,i,r)) : L.View}
    X.simulate(a,xs,r,i,h,m,ih(ys,i,j,c,g,U.simulate(a,xs,ys,i,ls,m,rec,key),length),held,sign)
