import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./CallPath.bend as P
import ./ImageTypeStore.bend as Write
import ./ImageTypeCommit.bend as N

# A successful classifier returns one bit on the stack, along with
# the whole revised table and a restored alias state.
def end(r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def ret() -> W.Code:
  A.after(24n,C.main())

def last() -> W.Code:
  A.after(1n,C.raw())

def leave(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(last(),W.leave(f),m)

def post(f: W.Flow,+m: Nat) -> W.Flow:
  leave(W.exec(ret(),f,m),m)

def exit(+f: W.Flow,m: Nat,ys: List<&2,List<&2,Nat>>,slot: W.Slot) -> W.Flow:
  +m = m
  read = W.push(slot,L.frame(f),W.EmptyStack{},R.state(ys))
  leave(W.exec(A.after(1n,ret()),read,m),m)

def complete(+p: W.Slot,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,ok: L.Holds(N.goal(p,i,r),f)) ->
  {R.finish(post(f,m)) == end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(post(_,m)) == W.Trap{} : W.Flow}
      {==}
    case X.Flagged{+c,+ys}:
      (same,rec,key,v) = ok
      +out = end(X.Flagged{c,ys})
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {R.finish(post(_,m)) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(L.frame(f),3n),W.Flag{c},v) :
        {R.finish(exit(f,m,ys,_)) == out : W.Flow}
      {==}

def emit(+p: W.Slot,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,ok: {L.look(f) == N.goal(p,i,r) : L.View}) ->
  {R.finish(post(f,m)) == end(r) : W.Flow}:
  +g = F.path(f)
  R.use(post(f,m),post(g,m),end(r),
    P.block(last(),W.exec(ret(),f,m),W.exec(ret(),g,m),m,F.through(ret(),f,m)),
    complete(p,i,g,m,r,L.evidence(f,N.goal(p,i,r),ok)))

def store(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
          ok: L.Holds(N.goal(R.owner(a,xs),i,r),f),length: N.length(a,r)) ->
  {L.look(W.exec(Write.body(),f,m)) == N.goal(R.owner(a,xs),i,N.commit(i,r)) : L.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {L.look(W.exec(Write.body(),_,m)) == L.SizeStop{} : L.View}
      {==}
    case X.Flagged{+c,+ys}:
      (same,rec,key,v) = ok
      +out = N.goal(R.owner(a,xs),i,N.commit(i,X.Flagged{c,ys}))
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {L.look(W.exec(Write.body(),_,m)) == out : L.View}
      N.simulate(a,xs,ys,L.frame(f),m,i,c,rec,key,v,length)

def write(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
          ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {L.look(W.exec(Write.body(),f,m)) == N.goal(R.owner(a,xs),i,N.commit(i,r)) : L.View}:
  +p = R.owner(a,xs)
  +g = F.path(f)
  L.use(W.exec(Write.body(),f,m),W.exec(Write.body(),g,m),N.goal(p,i,N.commit(i,r)),
    F.through(Write.body(),f,m),store(a,xs,i,g,m,r,L.evidence(f,N.goal(p,i,r),ok),length))

def tail() -> W.Code:
  A.after(23n,C.main())

def compose(+f: W.Flow,+m: Nat) ->
  {W.exec(tail(),f,m) == W.exec(ret(),W.exec(Write.body(),f,m),m) : W.Flow}:
  J.compose(J.prefix(Write.body()),ret(),f,m)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
             ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r)) ->
  {R.finish(leave(W.exec(tail(),f,m),m)) == end(N.commit(i,r)) : W.Flow}:
  +g = W.exec(Write.body(),f,m)
  %Equal.sym(W.Flow,W.exec(tail(),f,m),W.exec(ret(),g,m),compose(f,m)) :
    {R.finish(leave(_,m)) == end(N.commit(i,r)) : W.Flow}
  emit(R.owner(a,xs),i,g,m,N.commit(i,r),write(a,xs,i,f,m,r,ok,length))
