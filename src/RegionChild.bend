import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionLoop.bend as U
import ./RegionFetch.bend as G
import ./RegionSlice.bend as V
import ./RegionUpdate.bend as Y
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./SizeReturn.bend as R
import ./SizeCursor.bend as B
import ./SizeClass.bend as H
import ./SelectedFlow.bend as F

# Loading the child leaves the accumulator on the caller's stack for
# addition. The enum instead compares against local 3 after the call.
def tail(+k: U.Scan,op: W.Code) -> W.Code:
  V.join(k,G.ChildKey{},Y.call(k,op))

def launch(k: U.Scan,op: W.Code) -> W.Code:
  match k:
    case U.Variants{}: W.Step{W.Get{0n},tail(U.Variants{},op)}
    case other: W.Step{W.Get{3n},W.Step{W.Get{0n},tail(other,op)}}

def begin(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {W.exec(launch(k,op),R.start(ls,ys),m) == W.exec(tail(k,op),V.start(k,G.ChildKey{},a,xs,ls,ys,acc),m) : W.Flow}:
  match k:
    case U.Variants{}:
      +t = tail(U.Variants{},op)
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
        {W.exec(t,W.push(_,ls,W.EmptyStack{},R.state(ys)),m) == W.exec(t,V.start(U.Variants{},G.ChildKey{},a,xs,ls,ys,acc),m) : W.Flow}
      {==}
    case U.Fields{}:
      +t = tail(U.Fields{},op)
      +dest = W.exec(t,V.start(U.Fields{},G.ChildKey{},a,xs,ls,ys,acc),m)
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{acc},x) :
        {W.exec(W.Step{W.Get{0n},t},W.push(_,ls,W.EmptyStack{},R.state(ys)),m) == dest : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
        {W.exec(t,W.push(_,ls,R.value(acc),R.state(ys)),m) == dest : W.Flow}
      {==}
    case U.Items{}:
      +t = tail(U.Items{},op)
      +dest = W.exec(t,V.start(U.Items{},G.ChildKey{},a,xs,ls,ys,acc),m)
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{acc},x) :
        {W.exec(W.Step{W.Get{0n},t},W.push(_,ls,W.EmptyStack{},R.state(ys)),m) == dest : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
        {W.exec(t,W.push(_,ls,R.value(acc),R.state(ys)),m) == dest : W.Flow}
      {==}

def live(+k: U.Scan,+p: W.Slot,+ls: W.Locals,+j: Nat,+r: E.Reply) ->
  {Y.changed(k,G.ready(k,p,ls,j),r) == Y.changed(k,ls,r) : B.Head}:
  match k r:
    case _ E.Failed{}: {==}
    case U.Fields{} E.Width{w,ys}: {==}
    case U.Items{} E.Width{w,ys}: {==}
    case U.Variants{} E.Width{w,ys}: {==}

def saved(+k: U.Scan,+p: W.Slot,+ls: W.Locals,+j: Nat,+acc: Nat,
          owner: {W.get(ls,0n) == p : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {W.get(G.ready(k,p,ls,j),0n) == p : W.Slot}:
  match k:
    case U.Fields{}: owner
    case U.Items{}: owner
    case U.Variants{}: owner

def level(+k: U.Scan,+p: W.Slot,+ls: W.Locals,+j: Nat,+acc: Nat,
          x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {W.get(G.ready(k,p,ls,j),3n) == W.Long{acc} : W.Slot}:
  match k:
    case U.Fields{}: x
    case U.Items{}: x
    case U.Variants{}: x

def key(k: U.Scan,xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  H.wide(S.row_at(xs,U.wide(k,j)),10n)

def reply(+k: U.Scan,+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,acc: Nat,+m: Nat) -> E.Reply:
  D.combine(S.Modulo{m},U.mode(k),acc,Y.lookup(sub,xs,ys,key(k,xs,j),m))

def valid(+k: U.Scan) -> {G.valid(k,G.ChildKey{}) == True{} : Bool}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def execute(+k: U.Scan,+sub: S.Schedule,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,
            +a: R.ABI,+xs: List<&2,List<&2,Nat>>,ih: U.Query(sub,a,xs,m),
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
            cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(k,W.exec(launch(k,U.code(sub,1n,a,xs)),R.start(ls,ys),m)) ==
    Y.changed(k,ls,reply(k,sub,xs,ys,j,acc,m)) : B.Head}:
  +p = R.owner(a,xs)
  +op = U.code(sub,1n,a,xs)
  +r = reply(k,sub,xs,ys,j,acc,m)
  +v = Y.changed(k,ls,r)
  +f = W.exec(tail(k,op),V.start(k,G.ChildKey{},a,xs,ls,ys,acc),m)
  +g = W.exec(Y.call(k,op),V.loaded(k,G.ChildKey{},a,xs,ls,ys,acc,j),m)
  o = saved(k,p,ls,j,acc,owner,x)
  t = level(k,p,ls,j,acc,x)
  %Equal.sym(W.Flow,W.exec(launch(k,op),R.start(ls,ys),m),f,begin(k,op,ls,ys,acc,m,a,xs,owner,x)) :
    {U.look(k,_) == v : B.Head}
  %live(k,p,ls,j,r) : {U.look(k,f) == _ : B.Head}
  U.use(k,f,g,Y.changed(k,G.ready(k,p,ls,j),r),
    V.enter(k,G.ChildKey{},Y.call(k,op),a,xs,ls,ys,acc,m,j,valid(k),owner,cursor,inside),
    Y.execute(k,sub,G.ready(k,p,ls,j),ys,acc,m,a,xs,key(k,xs,j),ih,o,t,length))

def reject(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,
           +a: R.ABI,+xs: List<&2,List<&2,Nat>>,+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           x: {W.get(ls,3n) == W.Long{acc} : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
           outside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(W.exec(launch(k,op),R.start(ls,ys),m)) == W.Trap{} : W.Flow}:
  +f = W.exec(tail(k,op),V.start(k,G.ChildKey{},a,xs,ls,ys,acc),m)
  %Equal.sym(W.Flow,W.exec(launch(k,op),R.start(ls,ys),m),f,begin(k,op,ls,ys,acc,m,a,xs,owner,x)) :
    {F.path(_) == W.Trap{} : W.Flow}
  V.reject(k,G.ChildKey{},Y.call(k,op),a,xs,ls,ys,acc,m,j,valid(k),owner,cursor,outside)
