import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./ImageTypeRule.bend as X
import ./ImageTypeExecution.bend as Image
import ./ImageTypeCode.bend as Classifier
import ./SizeCode.bend as Size
import ./ImageCode.bend as Fields
import ./ImageTypePublish.bend as Pub
import ./ImageTypeChild.bend as Child
import ./LayoutChildren.bend as Q
import ./CloneCode.bend as C
import ./CloneProbe.bend as B

def image(a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.image(1n+S.rows(R.initial(a)),1n+S.rows(xs))

def test() -> W.Code:
  A.after(3n,A.block(11n,C.main()))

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

def outcome(t: W.Code,r: X.Reply,ls: W.Locals,+m: Nat) -> W.Flow:
  W.exec(t,W.leave(W.exec(test(),R.bind(Pub.end(r),ls),m)),m)

def change(+t: W.Code,+code: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           ok: {R.finish(W.exec(code,R.start(K.params(False{},R.owner(a,xs),i,W.shared(ls)),ys),m)) ==
             Pub.end(r) : W.Flow}) ->
  {B.read(W.exec(W.Block{C.call(code),t},R.start(ls,ys),m)) == B.read(outcome(t,r,ls,m)) : B.Read}:
  +f = W.exec(C.call(code),R.start(ls,ys),m)
  +g = W.exec(test(),R.bind(Pub.end(r),ls),m)
  +next = outcome(t,r,ls,m)
  B.use(W.exec(t,W.leave(f),m),next,B.read(next),P.block(t,f,g,m,invoke(code,a,xs,ys,i,ls,m,owner,key,r,ok)),{==})

def execute(+t: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {B.read(W.exec(W.Block{C.call(image(a,xs)),t},R.start(ls,ys),m)) ==
    B.read(outcome(t,X.run(S.Modulo{m},xs,ys,i),ls,m)) : B.Read}:
  change(t,Classifier.whole(Size.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
      Fields.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),a,xs,ys,i,ls,m,
    X.run(S.Modulo{m},xs,ys,i),owner,key,Image.revised(a,xs,ys,i,m,False{},W.shared(ls),length))
