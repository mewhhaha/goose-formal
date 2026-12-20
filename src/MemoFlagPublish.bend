import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./CallPath.bend as P
import ./MemoFlag.bend as N

# A successful classifier returns one bit on the stack, along with
# the whole revised table and a restored alias state.
def end(r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def ret() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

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

# A call site proves its concrete setter implements this contract for
# either flag and every table returned by its child queries.
def Setter(+code: W.Code,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+ls: W.Locals -> @+b: Bool ->
  @rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @v: {W.get(ls,3n) == W.Flag{b} : W.Slot} ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {L.look(W.exec(code,R.start(ls,ys),m)) == N.goal(R.owner(a,xs),i,N.commit(n,i,X.Flagged{b,ys})) : L.View}

def store(+code: W.Code,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
          ok: L.Holds(N.goal(R.owner(a,xs),i,r),f),length: N.length(a,r),setter: Setter(code,n,a,xs,i,m)) ->
  {L.look(W.exec(code,f,m)) == N.goal(R.owner(a,xs),i,N.commit(n,i,r)) : L.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {L.look(W.exec(code,_,m)) == L.SizeStop{} : L.View}
      %J.stop(code,m) : {L.look(_) == L.SizeStop{} : L.View}
      {==}
    case X.Flagged{+c,+ys}:
      (same,rec,key,v) = ok
      +out = N.goal(R.owner(a,xs),i,N.commit(n,i,X.Flagged{c,ys}))
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {L.look(W.exec(code,_,m)) == out : L.View}
      setter(ys,L.frame(f),c,rec,key,v,length)

def write(+code: W.Code,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
          ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r),setter: Setter(code,n,a,xs,i,m)) ->
  {L.look(W.exec(code,f,m)) == N.goal(R.owner(a,xs),i,N.commit(n,i,r)) : L.View}:
  +p = R.owner(a,xs)
  +g = F.path(f)
  L.use(W.exec(code,f,m),W.exec(code,g,m),N.goal(p,i,N.commit(n,i,r)),
    F.through(code,f,m),store(code,n,a,xs,i,g,m,r,L.evidence(f,N.goal(p,i,r),ok),length,setter))

def simulate(+block: W.Code,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,+m: Nat,+r: X.Reply,
             ok: {L.look(f) == N.goal(R.owner(a,xs),i,r) : L.View},length: N.length(a,r),
             setter: Setter(W.Block{block,W.End{}},n,a,xs,i,m)) ->
  {R.finish(leave(W.exec(W.Block{block,ret()},f,m),m)) == end(N.commit(n,i,r)) : W.Flow}:
  +code : W.Code = W.Block{block,W.End{}}
  +g = W.exec(code,f,m)
  %Equal.sym(W.Flow,W.exec(W.Block{block,ret()},f,m),W.exec(ret(),g,m),J.single(J.EnterBlock{block},ret(),f,m)) :
    {R.finish(leave(_,m)) == end(N.commit(n,i,r)) : W.Flow}
  emit(R.owner(a,xs),i,g,m,N.commit(n,i,r),write(code,n,a,xs,i,f,m,r,ok,length,setter))
