import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./DiagnosticCode.bend as Q
import ./SelectedFlow.bend as F
import ./TripNumbers.bend as N
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripFlow.bend as L
import ./TripLoop.bend as T

# Each stage gets 66 rounds. This includes the final failed test
# when the last write used the largest subscript 64.
def after(s: T.Stage,k: Nat) -> W.Code:
  W.round_mark(32n,W.rounds_left(k,32n,T.loop(s)))

def run(+s: T.Stage,k: Nat,j: Nat,n: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals,g: D.Grid,m: Nat) -> W.Flow:
  +args = T.args(s,j,n,p,xs,ls)
  F.path(A.run(W.rounds_left(k,32n,T.loop(s)),A.ready(args),g,m))

def move(+s: T.Stage,k: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.looped_within(after(s,k),W.leave(f),m,3120n))

def advance(+s: T.Stage,+k: Nat,+locals: W.Locals,+g: D.Grid,+m: Nat,+outflow: W.Flow,
            ok: {T.step(s,locals,g,m) == outflow : W.Flow}) ->
  {F.path(A.run(W.rounds_left(1n+k,32n,T.loop(s)),A.ready(locals),g,m)) == move(s,k,outflow,m) : W.Flow}:
  +raw = A.run(T.loop(s),A.ready(locals),g,m)
  +end = W.leave(outflow)
  +a = F.path(W.looped_within(after(s,k),W.leave(raw),m,3120n))
  +b = F.path(W.looped_within(after(s,k),F.path(end),m,3120n))
  +c = F.path(W.looped_within(after(s,k),end,m,3120n))
  Equal.trans(W.Flow,a,b,c,
    L.exec(~W.round_start,10n,3120n,after(s,k),W.leave(raw),m,F.path(end),F.leave(raw,outflow,ok)),
    Equal.sym(W.Flow,c,b,L.through(~W.round_start,10n,3120n,after(s,k),end,m)))

def jump(+s: T.Stage,+k: Nat,+i: Nat,+n: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid,+m: Nat,
         fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {move(s,k,T.jump(s,i,g,T.args(s,i,n,p,xs,ls)),m) ==
   run(s,k,1n+i,n,p,xs,T.writes(s,i,g,T.args(s,i,n,p,xs,ls)),T.updated(s,i,g),m) : W.Flow}:
  +args = T.args(s,i,n,p,xs,ls)
  +writes = T.writes(s,i,g,args)
  +here = T.updated(s,i,g)
  +code = W.rounds_left(k,32n,T.loop(s))
  +done = run(s,k,1n+i,n,p,xs,writes,here,m)
  +locals = W.new_round(32n,T.pushed(s,i,g,args))
  +fresh = A.ready(T.args(s,S.sum(64n,i,1n),n,p,xs,writes))
  %Equal.sym(W.Locals,locals,fresh,T.refresh(s,i,n,p,xs,ls,g)) :
    {F.path(A.run(code,_,here,m)) == done : W.Flow}
  %Equal.sym(Nat,S.sum(64n,i,1n),1n+i,N.increment(i,fit)) :
    {run(s,k,_,n,p,xs,writes,here,m) == done : W.Flow}
  {==}

def finish(ls: W.Locals,g: D.Grid) -> W.Flow:
  W.Jump{0n,A.ready(ls),D.state(g)}

# The result is a pure iteration of the two stores, including the local
# assignments on the way. It contains no W.machine or W.looped_within.
def body(s: T.Stage) -> W.Code:
  match s:
    case T.Seed{}: Q.select(Q.body(),123n,1n)
    case T.Rotate{}: Q.select(Q.outer(),54n,1n)

def lowered(s: T.Stage) -> W.Code:
  # When a block with a loop ends the code, W.behind appends an empty
  # block. Select the actual loop block independently of its successor.
  Q.select(W.with_trips(body(s),32n,W.Trip{Nat.add(65n,1n),W.NoTrips{},W.NoTrips{}},W.NoCallee{}),0n,1n)

def split(+s: T.Stage) ->
  {lowered(s) == W.Block{after(s,66n),W.End{}} : W.Code}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def leave(+code: W.Code,+ls: W.Locals,+g: D.Grid,+m: Nat,+outflow: W.Flow,
          ok: {F.path(A.run(code,ls,g,m)) == outflow : W.Flow}) ->
  {F.path(A.run(W.Block{code,W.End{}},ls,g,m)) == F.path(W.leave(outflow)) : W.Flow}:
  +raw = A.run(code,ls,g,m)
  +end = W.leave(raw)
  %Equal.sym(W.Flow,W.looped_within(W.End{},end,m,3120n),end,
    L.ended(~W.round_start,10n,3120n,end,m)) :
      {F.path(_) == F.path(W.leave(outflow)) : W.Flow}
  F.leave(raw,outflow,ok)
