import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeFrame.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeExecution.bend as Image
import ./ImageTypeCode.bend as Classifier
import ./SizeCode.bend as Size
import ./ImageCode.bend as Fields
import ./ImageTypePublish.bend as Pub
import ./ImageTypeChild.bend as Child
import ./LayoutChildren.bend as Q
import ./RegionCode.bend as C
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./RegionLoop.bend as U
import ./RegionRows.bend as Rows

def image(a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.image(1n+S.rows(R.initial(a)),1n+S.rows(xs))

def branch(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.branch(image(a,xs),U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs))

def tail(s: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  A.after(1n,branch(s,a,xs))

def test() -> W.Code:
  A.after(3n,A.body(C.choice()))

def result(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: X.Reply) -> E.Reply:
  D.after(xs,i,r,+mode => +zs => +j => D.run(s,S.Modulo{m},mode,xs,zs,j,0n))

def miss(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: Nat) -> E.Reply:
  result(s,m,xs,i,X.run(S.Modulo{m},xs,ys,i))

# The suspended frame receives both the flag and the table returned by
# cc_image_type. Its header still supplies the two recursion bounds.
def resume(+f: W.Flow,+ls: W.Locals,+r: X.Reply,ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == R.bind(Pub.end(r),ls) : W.Flow}:
  %ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def invoke(+code: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +r: X.Reply,ok: {R.finish(W.exec(code,R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys),m)) ==
             Pub.end(r) : W.Flow}) ->
  {F.path(W.exec(C.call(code),R.start(ls,ys),m)) ==
   F.path(W.exec(test(),R.bind(Pub.end(r),ls),m)) : W.Flow}:
  +p = R.owner(a,xs)
  +call = Q.invoke(code,p,i,ys,ls,m)
  +frame = K.params(False{},p,i,W.shared(ls))
  +f = W.exec(code,R.start(frame,ys),m)
  +next = R.bind(Pub.end(r),ls)
  %Equal.sym(W.Flow,W.exec(C.call(code),R.start(ls,ys),m),W.exec(test(),call,m),
    Child.load(C.target(),code,test(),a,xs,ys,i,ls,m,owner,key)) :
      {F.path(_) == F.path(W.exec(test(),next,m)) : W.Flow}
  F.exec(test(),call,m,next,resume(f,ls,r,ok))

def after(t: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.leave(W.exec(t,W.leave(f),m))

def paths(+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(after(t,f,m)) == F.path(after(t,g,m)) : W.Flow}:
  +x = W.exec(t,W.leave(f),m)
  +y = W.exec(t,W.leave(g),m)
  Equal.trans(W.Flow,F.path(W.leave(x)),F.path(W.leave(F.path(y))),F.path(W.leave(y)),
    F.leave(x,F.path(y),P.block(t,f,g,m,ok)),Equal.sym(W.Flow,F.path(W.leave(y)),F.path(W.leave(F.path(y))),F.leaving(y)))

def Dispatch(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {L.look(W.leave(W.exec(tail(s,a,xs),R.start(ls,ys),m))) ==
   U.goal(R.owner(a,xs),i,result(s,m,xs,i,X.Flagged{False{},ys})) : L.View}

def select(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           length: Rows.ImageHeld(H.Count{},S.rows(R.initial(a)),r),next: Dispatch(s,a,xs,i,ls,m)) ->
  {L.look(after(tail(s,a,xs),W.exec(test(),R.bind(Pub.end(r),ls),m),m)) ==
   U.goal(R.owner(a,xs),i,result(s,m,xs,i,r)) : L.View}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},+ys}: next(ys,length)
    case X.Flagged{True{},+ys}:
      %owner : {L.live(W.SetAt{3n,W.Long{1n},ls},R.state(ys)) ==
        L.LiveSize{_,W.Long{i},W.Long{1n},R.state(ys)} : L.View}
      %key : {L.live(W.SetAt{3n,W.Long{1n},ls},R.state(ys)) ==
        L.LiveSize{W.get(ls,0n),_,W.Long{1n},R.state(ys)} : L.View}
      {==}

# Split the outer block before inspecting either selected path. Its
# operand stack is empty at entry and there is nothing to restore.
def split(+block: W.Code,+code: W.Code,+t: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+v: L.View,
          same: {block == W.Block{code,t} : W.Code},
          ok: {L.look(after(t,W.exec(code,R.start(ls,ys),m),m)) == v : L.View}) ->
  {L.look(W.leave(W.exec(block,R.start(ls,ys),m))) == v : L.View}:
  %Equal.sym(W.Code,block,W.Block{code,t},same) :
    {L.look(W.leave(W.exec(_,R.start(ls,ys),m))) == v : L.View}
  ok

def combine(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            +key: {W.get(ls,1n) == W.Long{i} : W.Slot},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            next: Dispatch(s,a,xs,i,ls,m),+code: W.Code,
            same: {branch(s,a,xs) == W.Block{C.call(code),tail(s,a,xs)} : W.Code},
            ok: {R.finish(W.exec(code,R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys),m)) ==
               Pub.end(X.run(S.Modulo{m},xs,ys,i)) : W.Flow}) ->
  {L.look(W.leave(W.exec(branch(s,a,xs),R.start(ls,ys),m))) ==
   U.goal(R.owner(a,xs),i,miss(s,m,xs,ys,i)) : L.View}:
  +t = tail(s,a,xs)
  +r = X.run(S.Modulo{m},xs,ys,i)
  +f = W.exec(C.call(code),R.start(ls,ys),m)
  +g = W.exec(test(),R.bind(Pub.end(r),ls),m)
  +q : H.Probe = H.Count{}
  +goal = U.goal(R.owner(a,xs),i,result(s,m,xs,i,r))
  split(branch(s,a,xs),C.call(code),t,ls,ys,m,goal,same,
    L.use(after(t,f,m),after(t,g,m),goal,
      paths(t,f,g,m,invoke(code,a,xs,ys,i,ls,m,owner,key,r,ok)),
      select(s,a,xs,i,ls,m,r,owner,key,
        (%length : Rows.ImageHeld(q,_,r) Rows.image(q,S.Modulo{m},xs,ys,i,{==})),next)))

# The block equality ties the separately proved classifier to the
# original call instruction before execution unfolds either program.
def execute(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            +key: {W.get(ls,1n) == W.Long{i} : W.Slot},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            next: Dispatch(s,a,xs,i,ls,m)) ->
  {L.look(W.leave(W.exec(branch(s,a,xs),R.start(ls,ys),m))) ==
   U.goal(R.owner(a,xs),i,miss(s,m,xs,ys,i)) : L.View}:
  combine(s,a,xs,ys,i,ls,m,owner,key,length,next,
    Classifier.whole(Size.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
      Fields.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),{==},
    Image.revised(a,xs,ys,i,m,False{},W.shared(ls),length))

def count(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Rows.Held(H.Count{},S.rows(R.initial(a)),miss(s,m,xs,ys,i)):
  +q : H.Probe = H.Count{}
  +p : S.Policy = S.Modulo{m}
  %length : Rows.Held(q,_,miss(s,m,xs,ys,i))
  Rows.after(q,S.rows(ys),s,p,xs,i,X.run(p,xs,ys,i),Rows.image(q,p,xs,ys,i,{==}),
    +mode => +zs => +j => Rows.frame(s,q,p,mode,xs,zs,j,0n,{==}))
