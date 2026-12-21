import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./ImageFrame.bend as Y
import ./CallPath.bend as P
import ./ImageTypeReady.bend as E
import ./SizeExit.bend as Exit
import ./ImageTypeLoad.bend as Load
import ./ImageTypeValue.bend as Value
import ./ImageTypeBranch.bend as Branch

def post() -> W.Code:
  A.after(38n,Load.array())

def advance(first: W.Code,child: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.leave(W.exec(Branch.tail(first,child),W.leave(f),m))

def view(first: W.Code,child: W.Code,f: W.Flow,+m: Nat) -> L.View:
  L.look(advance(first,child,W.exec(post(),f,m),m))

def keep(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,+b: Bool,
         ok: Value.Selected(R.owner(a,xs),i,ys,F.path(f),b),
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  E.Pending(a,xs,i,view(first,child,f,m),X.write(ys,i,Some{b})):
  (+ls,same,rec,key) = ok
  +g = Y.answer(ys,ls,Some{b})
  +x = W.exec(post(),f,m)
  +y = W.exec(post(),g,m)
  +tail = Branch.tail(first,child)
  +u = W.exec(tail,W.leave(x),m)
  +v = W.exec(tail,W.leave(y),m)
  +goal = X.write(ys,i,Some{b})
  E.chosen(a,xs,i,view(first,child,f,m),goal,view(first,child,g,m),
    E.view(W.leave(u),W.leave(v),Exit.step(u,v,P.block(tail,x,y,m,F.exec(post(),f,m,g,same)))),
    E.result(a,xs,ys,i,ls,Some{b},m,rec,key,length))

def array(first: W.Code,child: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> L.View:
  L.look(advance(first,child,W.exec(Load.array(),R.start(ls,ys),m),m))

def open(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  I.open(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n))

def result(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ls: W.Locals,+m: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  E.Pending(a,xs,i,array(first,child,ls,ys,m),X.write(ys,i,Some{open(ys,i)})):
  +entry = R.start(ls,ys)
  +v = W.exec(Value.first(),entry,m)
  +k = Value.mode(ys,i)
  %Equal.sym(Bool,open(ys,i),Value.open(ys,i),Equal.sym(Bool,Value.open(ys,i),open(ys,i),
    Value.either_mode(Nat.is_eq(k,1n),Nat.is_eq(k,2n),Value.negative(ys,i)))) :
    E.Pending(a,xs,i,array(first,child,ls,ys,m),X.write(ys,i,Some{_}))
  %Equal.sym(W.Flow,W.exec(Load.array(),entry,m),W.exec(post(),v,m),J.compose(J.prefix(Value.first()),post(),entry,m)) :
    E.Pending(a,xs,i,L.look(advance(first,child,_,m)),X.write(ys,i,Some{Value.open(ys,i)}))
  keep(first,child,a,xs,ys,i,m,v,Value.open(ys,i),Value.select(a,xs,ys,ls,i,m,rec,key,inside),length)
