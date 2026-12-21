import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionLoop.bend as U
import ./RegionFetch.bend as G
import ./RegionSlice.bend as V
import ./RegionUpdate.bend as Y
import ./RegionCache.bend as E
import ./SizeReturn.bend as R
import ./SizeCursor.bend as B
import ./SizeLive.bend as L
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J

def end(k: U.Scan) -> W.Code:
  W.Step{W.Set{U.index(k)},W.Loop{W.End{},W.End{}}}

def hop(+k: U.Scan) -> W.Code:
  V.join(k,G.Successor{},end(k))

def next(+k: U.Scan,xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  U.link(k,S.cell(S.row_at(xs,U.wide(k,j)),6n))

def goal(+k: U.Scan,p: W.Slot,i: Nat,j: Nat,xs: List<&2,List<&2,Nat>>,r: E.Reply) -> B.Head:
  match r:
    case E.Failed{}: B.NoHead{}
    case E.Width{w,ys}: U.entry(k,p,i,next(k,xs,j),w,ys)

def valid(+k: U.Scan) -> {G.valid(k,G.Successor{}) == True{} : Bool}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def reached(+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {U.look(k,W.exec(end(k),V.loaded(k,G.Successor{},a,xs,ls,ys,0n,j),m)) ==
    B.EnterSize{W.get(ls,0n),W.get(ls,1n),U.slot(k,next(k,xs,j)),W.get(ls,3n),R.state(ys)} : B.Head}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def execute(+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+w: Nat,+m: Nat,+f: W.Flow,
            ok: U.Holds(k,U.entry(k,R.owner(a,xs),i,j,w,ys),f),
            inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool}) ->
  {U.look(k,W.exec(hop(k),f,m)) == U.entry(k,R.owner(a,xs),i,next(k,xs,j),w,ys) : B.Head}:
  (same,o,key,cursor,x) = ok
  +o = o
  +p = R.owner(a,xs)
  +ls = L.frame(f)
  +v = U.entry(k,p,i,next(k,xs,j),w,ys)
  +g = W.exec(end(k),V.loaded(k,G.Successor{},a,xs,ls,ys,0n,j),m)
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {U.look(k,W.exec(hop(k),_,m)) == v : B.Head}
  U.use(k,W.exec(hop(k),R.start(ls,ys),m),g,v,
    V.enter(k,G.Successor{},end(k),a,xs,ls,ys,0n,m,j,valid(k),o,cursor,inside),
    (%o : {U.look(k,g) == U.entry(k,_,i,next(k,xs,j),w,ys) : B.Head}
     %key : {U.look(k,g) == B.EnterSize{W.get(ls,0n),_,U.slot(k,next(k,xs,j)),W.Long{w},R.state(ys)} : B.Head}
     %x : {U.look(k,g) == B.EnterSize{W.get(ls,0n),W.get(ls,1n),U.slot(k,next(k,xs,j)),_,R.state(ys)} : B.Head}
     reached(k,a,xs,ys,j,ls,m)))

def continue(+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+f: W.Flow,+r: E.Reply,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
             ok: {U.look(k,f) == Y.changed(k,ls,r) : B.Head}) ->
  {U.look(k,W.exec(hop(k),f,m)) == goal(k,R.owner(a,xs),i,j,xs,r) : B.Head}:
  match r:
    case E.Failed{}:
      +eq : {F.path(f) == W.Trap{} : W.Flow} = U.evidence(k,f,B.NoHead{},ok)
      U.use(k,W.exec(hop(k),f,m),W.exec(hop(k),W.Trap{},m),B.NoHead{},F.exec(hop(k),f,m,W.Trap{},eq),
        (%J.stop(hop(k),m) : {U.look(k,_) == B.NoHead{} : B.Head} {==}))
    case E.Width{+w,+ys}:
      +p = R.owner(a,xs)
      +v = U.entry(k,p,i,j,w,ys)
      +eq : {U.look(k,f) == v : B.Head} =
        (%owner : {U.look(k,f) == U.entry(k,_,i,j,w,ys) : B.Head}
         %key : {U.look(k,f) == B.EnterSize{W.get(ls,0n),_,U.slot(k,j),W.Long{w},R.state(ys)} : B.Head}
         %cursor : {U.look(k,f) == B.EnterSize{W.get(ls,0n),W.get(ls,1n),_,W.Long{w},R.state(ys)} : B.Head}
         ok)
      U.use(k,W.exec(hop(k),f,m),W.exec(hop(k),F.path(f),m),goal(k,p,i,j,xs,E.Width{w,ys}),F.through(hop(k),f,m),
        execute(k,a,xs,ys,i,j,w,m,F.path(f),U.evidence(k,f,v,eq),inside))
