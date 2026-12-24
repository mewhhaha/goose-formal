import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./CodeJoin.bend as J
import ./SizeStores.bend as U
import ./CallPath.bend as P
import ./Target.bend as T

def ret() -> W.Code:
  A.after(57n,C.main())

def last() -> W.Code:
  A.after(1n,T.cc_size_class_body())

def leave(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(last(),W.leave(f),m)

def post(f: W.Flow,+m: Nat) -> W.Flow:
  leave(W.exec(ret(),f,m),m)

def exit(+f: W.Flow,m: Nat,ys: List<&2,List<&2,Nat>>,slot: W.Slot) -> W.Flow:
  +m = m
  read = W.push(slot,L.frame(f),W.EmptyStack{},R.state(ys))
  leave(W.exec(A.after(1n,ret()),read,m),m)

def complete(+p: W.Slot,+i: Nat,+f: W.Flow,+m: Nat,+r: D.Reply,ok: L.Holds(L.goal(p,i,r),f)) ->
  {R.finish(post(f,m)) == R.end(r) : W.Flow}:
  match r:
    case D.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(post(_,m)) == W.Trap{} : W.Flow}
      {==}
    case D.Sized{+c,+ys}:
      (same,rec,key,v) = ok
      +out = R.end(D.Sized{c,ys})
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {R.finish(post(_,m)) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(L.frame(f),3n),W.Long{D.size(c)},v) :
        {R.finish(exit(f,m,ys,_)) == out : W.Flow}
      {==}

def emit(+p: W.Slot,+i: Nat,+f: W.Flow,+m: Nat,+r: D.Reply,ok: {L.look(f) == L.goal(p,i,r) : L.View}) ->
  {R.finish(post(f,m)) == R.end(r) : W.Flow}:
  +g = F.path(f)
  R.use(post(f,m),post(g,m),R.end(r),
    P.block(last(),W.exec(ret(),f,m),W.exec(ret(),g,m),m,F.through(ret(),f,m)),
    complete(p,i,g,m,r,L.evidence(f,L.goal(p,i,r),ok)))

def same_length(a: R.ABI,r: D.Reply) -> Type:
  H.Held(H.Count{},S.rows(R.initial(a)),r)

def store(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: D.Reply,
          ok: L.Holds(L.goal(R.owner(a,xs),i,r),f),length: same_length(a,r)) ->
  {L.look(W.exec(U.body(),f,m)) == L.goal(R.owner(a,xs),i,D.write(i,r)) : L.View}:
  match r:
    case D.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {L.look(W.exec(U.body(),_,m)) == L.SizeStop{} : L.View}
      {==}
    case D.Sized{+c,+ys}:
      (same,rec,key,v) = ok
      +out = L.goal(R.owner(a,xs),i,D.write(i,D.Sized{c,ys}))
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {L.look(W.exec(U.body(),_,m)) == out : L.View}
      U.simulate(a,xs,ys,L.frame(f),m,i,c,rec,key,v,length)

def write(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: D.Reply,
          ok: {L.look(f) == L.goal(R.owner(a,xs),i,r) : L.View},length: same_length(a,r)) ->
  {L.look(W.exec(U.body(),f,m)) == L.goal(R.owner(a,xs),i,D.write(i,r)) : L.View}:
  +p = R.owner(a,xs)
  +g = F.path(f)
  L.use(W.exec(U.body(),f,m),W.exec(U.body(),g,m),L.goal(p,i,D.write(i,r)),
    F.through(U.body(),f,m),store(a,xs,i,g,m,r,L.evidence(f,L.goal(p,i,r),ok),length))

def tail() -> W.Code:
  A.after(45n,C.main())

def compose(+f: W.Flow,+m: Nat) ->
  {W.exec(tail(),f,m) == W.exec(ret(),W.exec(U.body(),f,m),m) : W.Flow}:
  J.compose(J.prefix(U.body()),ret(),f,m)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: D.Reply,
             ok: {L.look(f) == L.goal(R.owner(a,xs),i,r) : L.View},length: same_length(a,r)) ->
  {R.finish(leave(W.exec(tail(),f,m),m)) == R.end(D.write(i,r)) : W.Flow}:
  +g = W.exec(U.body(),f,m)
  %Equal.sym(W.Flow,W.exec(tail(),f,m),W.exec(ret(),g,m),compose(f,m)) :
    {R.finish(leave(_,m)) == R.end(D.write(i,r)) : W.Flow}
  emit(R.owner(a,xs),i,g,m,D.write(i,r),write(a,xs,i,f,m,r,ok,length))
