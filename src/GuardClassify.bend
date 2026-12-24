import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./LayoutSchedule.bend as J
import ./SizeClass.bend as D
import ./SizeCode.bend as C
import ./SizeExecution.bend as X
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./SizeFrame.bend as H
import ./ImageTypeRule.bend as I
import ./GuardQualify.bend as Q
import ./GuardScanCode.bend as G

# This caller needs only the size query. As in LayoutChildren.size,
# execution starts with private locals, and only the selected return
# restores the suspended caller. The receiver includes every child write.
def size(+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))

def test() -> W.Code:
  W.Step{W.Const64{1n},W.Step{W.Eq64{},W.End{}}}

def invoke(child: W.Code,p: W.Slot,i: Nat,ys: List<&2,List<&2,Nat>>,+ls: W.Locals,m: Nat) -> W.Flow:
  W.resume(W.exec(child,R.start(K.params(False{},p,i,W.shared(ls)),ys),m),ls)

def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,m: Nat) -> D.Reply:
  I.classify(xs,ys,i,S.Modulo{m})

def frame(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) ->
  H.Held(H.Count{},S.rows(ys),answer(xs,ys,i,m)):
  H.frame(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),H.Count{},S.Modulo{m},xs,ys,D.At{i},D.Class0{},{==})

def linked(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+d: Nat,+n: Nat,
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(C.linked(d,n),R.owner(a,xs),i,ys,ls,m)) ==
    R.bind(R.end(D.run(S.schedule(d,n),S.Modulo{m},xs,ys,D.At{i},D.Class0{})),ls) : W.Flow}:
  +s = S.schedule(d,n)
  +r = D.run(s,S.Modulo{m},xs,ys,D.At{i},D.Class0{})
  +entry = R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys)
  %C.schedule(d,n) : {F.path(W.resume(W.exec(_,entry,m),ls)) == R.bind(R.end(r),ls) : W.Flow}
  R.call(W.exec(C.code(s),entry,m),ls,r,
    X.induction(s,True{},a,xs,m,J.schedule(d,n))(ys,i,False{},W.shared(ls),length))

def load(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {W.exec(G.check(child),R.start(ls,ys),m) == W.exec(test(),invoke(child,R.owner(a,xs),i,ys,ls,m),m) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = W.exec(test(),invoke(child,p,i,ys,ls,m),m)
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {W.exec(A.after(1n,G.check(child)),W.push(_,ls,W.EmptyStack{},R.state(ys)),m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {W.exec(A.after(2n,G.check(child)),W.push(_,ls,W.Push{p,W.EmptyStack{}},R.state(ys)),m) == goal : W.Flow}
  {==}

def graded(+ls: W.Locals,+m: Nat,+r: D.Reply) ->
  {F.path(W.exec(test(),R.bind(R.end(r),ls),m)) == Q.grade(ls,r) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{c,ys}: {==}

def step(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+c: W.Code,+r: D.Reply,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         ok: {F.path(invoke(c,R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(r),ls) : W.Flow}) ->
  {F.path(W.exec(G.check(c),R.start(ls,ys),m)) == Q.grade(ls,r) : W.Flow}:
  +f = invoke(c,R.owner(a,xs),i,ys,ls,m)
  +g = R.bind(R.end(r),ls)
  %Equal.sym(W.Flow,W.exec(G.check(c),R.start(ls,ys),m),W.exec(test(),f,m),load(c,a,xs,i,ls,ys,m,owner,key)) :
    {F.path(_) == Q.grade(ls,r) : W.Flow}
  Equal.trans(W.Flow,F.path(W.exec(test(),f,m)),F.path(W.exec(test(),g,m)),Q.grade(ls,r),
    F.exec(test(),f,m,g,ok),graded(ls,m,r))

# The schedule was fixed by the original header, and no update of the
# rows changes their number.
def counted(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {D.run(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{i},D.Class0{}) == answer(xs,ys,i,m) : D.Reply}:
  %length : {D.run(S.schedule(1n+_,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{i},D.Class0{}) == answer(xs,ys,i,m) : D.Reply}
  {==}

def classify(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(G.check(size(a,xs)),R.start(ls,ys),m)) == Q.grade(ls,answer(xs,ys,i,m)) : W.Flow}:
  step(a,xs,ys,i,ls,m,size(a,xs),answer(xs,ys,i,m),owner,key,
    (%counted(a,xs,ys,i,m,length) : {F.path(invoke(size(a,xs),R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(_),ls) : W.Flow}
      linked(a,xs,ys,i,ls,m,1n+S.rows(R.initial(a)),1n+S.rows(xs),length)))
