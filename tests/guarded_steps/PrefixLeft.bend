import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./ImageTypeRule.bend as X
import ./MemoFlagPublish.bend as P
import ./SizeReturn.bend as R
import ./SizeExit.bend as E
import ./SizeClass.bend as D
import ./PrefixCode.bend as C
import ./PrefixFlow.bend as V

# Both boolean children receive the current mutable table and the
# original header. The result includes the complete successor table.
def Called(c: W.Code,p: W.Slot,k: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat,h: X.Reply) -> Type:
  {R.finish(V.invoke(c,p,k,ls,ys,m)) == P.end(h) : W.Flow}

def boolean(+c: W.Code,+t: W.Code,+p: W.Slot,+k: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+h: X.Reply,
            ok: Called(c,p,k,ls,ys,m,h)) ->
  {F.path(V.call(c,t,p,k,ls,ys,m)) == F.path(W.exec(t,R.bind(P.end(h),ls),m)) : W.Flow}:
  +f = V.invoke(c,p,k,ls,ys,m)
  F.exec(t,W.resume(f,ls),m,R.bind(P.end(h),ls),
    (%ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow} R.resume(f,ls)))

def negate(r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{b,ys}: X.Flagged{Bool.not(b),ys}

def first(r: D.Reply,h: X.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{D.Class1{},_}: negate(h)
    case D.Sized{_,ys}: X.Flagged{False{},ys}

def NeedsImage(y: W.Code,p: W.Slot,k: Nat,ls: W.Locals,m: Nat,r: D.Reply,h: X.Reply) -> Type:
  match r:
    case D.Sized{D.Class1{},ys}: Called(y,p,k,ls,ys,m,h)
    case _: Unit

# A jump skips the recursive arm. Normal flow continues with that arm.
def via(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{False{},ys}: R.start(ls,ys)
    case X.Flagged{True{},ys}: W.Jump{0n,ls,R.state(ys)}

def test(+ls: W.Locals,+m: Nat,+h: X.Reply) ->
  {F.path(W.leave(W.exec(V.image_test(),R.bind(P.end(h),ls),m))) == via(ls,negate(h)) : W.Flow}:
  match h:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},ys}: {==}

def classified(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
               +y: W.Code,+m: Nat,+r: D.Reply,+h: X.Reply,
               +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
               image: NeedsImage(y,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,h)) ->
  {F.path(W.leave(W.exec(V.test(y),R.bind(R.end(r),V.ready(R.owner(a,xs),j,ls)),m))) ==
    via(V.ready(R.owner(a,xs),j,ls),first(r,h)) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: {==}
    case D.Sized{D.Class2{},ys}: {==}
    case D.Sized{D.Class1{},+ys}:
      +p = R.owner(a,xs)
      +base = V.ready(p,j,ls)
      +k = V.key(xs,j)
      +u = W.exec(V.image(y),R.start(base,ys),m)
      +v = V.call(y,V.image_test(),p,k,base,ys,m)
      +w = W.exec(V.image_test(),R.bind(P.end(h),base),m)
      +out = via(base,negate(h))
      %Equal.sym(W.Flow,F.path(W.leave(u)),F.path(W.leave(v)),E.step(u,v,V.image_call(a,xs,ys,j,ls,y,m,owner))) :
        {_ == out : W.Flow}
      %Equal.sym(W.Flow,F.path(W.leave(v)),F.path(W.leave(w)),E.step(v,w,boolean(y,V.image_test(),p,k,base,ys,m,h,image))) :
        {_ == out : W.Flow}
      test(base,m,h)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
            +x: W.Code,+y: W.Code,+m: Nat,+r: D.Reply,+h: X.Reply,
            size: {R.finish(V.invoke(x,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),ys,m)) == R.end(r) : W.Flow},
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            image: NeedsImage(y,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,h)) ->
  {F.path(W.leave(W.exec(C.left(x,y),R.start(V.ready(R.owner(a,xs),j,ls),ys),m))) ==
    via(V.ready(R.owner(a,xs),j,ls),first(r,h)) : W.Flow}:
  +p = R.owner(a,xs)
  +base = V.ready(p,j,ls)
  +k = V.key(xs,j)
  +u = W.exec(C.left(x,y),R.start(base,ys),m)
  +v = V.call(x,V.test(y),p,k,base,ys,m)
  +w = W.exec(V.test(y),R.bind(R.end(r),base),m)
  +f = V.invoke(x,p,k,base,ys,m)
  +out = via(base,first(r,h))
  %Equal.sym(W.Flow,F.path(W.leave(u)),F.path(W.leave(v)),E.step(u,v,V.size_call(a,xs,ys,j,ls,x,y,m,owner))) :
    {_ == out : W.Flow}
  %Equal.sym(W.Flow,F.path(W.leave(v)),F.path(W.leave(w)),
    E.step(v,w,F.exec(V.test(y),W.resume(f,base),m,R.bind(R.end(r),base),R.call(f,base,r,size)))) :
    {_ == out : W.Flow}
  classified(a,xs,j,ls,y,m,r,h,owner,image)
