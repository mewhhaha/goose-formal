import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./DiagnosticIndex.bend as I
import ./DiagnosticSource.bend as U
import ./DiagnosticCode.bend as Q
import ./DiagnosticByte.bend as Y
import ./DiagnosticFold.bend as N
import ./TripSeedEntry.bend as H
import ./TripGrid.bend as A
import ./TripRead.bend as T
import ./TripOuterStage.bend as X
import ./TripStart.bend as B
import ./TripLocals.bend as L

def row(cols:Nat) -> W.Code:
  +inner : W.Trips = W.Trip{cols,W.NoTrips{},W.Trip{66n,W.NoTrips{},W.NoTrips{}}}
  W.with_trips(Q.outer(),32n,inner,W.NoCallee{})

def tail() -> W.Code:
  Q.select(Q.outer_loop(),7n,5n)

def step(cols:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(A.run(B.body(cols),ls,g,m))

def enter(cols:Nat,i:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  A.run(row(cols),W.SetAt{9n,W.Long{i},ls},g,m)

def progress(cols:Nat,i:Nat,ls:W.Locals,g:D.Grid,+m:Nat) -> W.Flow:
  F.path(W.looped_within(tail(),W.leave(enter(cols,i,ls,g,m)),m,3120n))

def gate(+cols:Nat,+i:Nat,+n:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(Z.compare(i,n)),W.Jump{1n,ls,D.state(g)},progress(cols,i,ls,g,m))

def header(+cols:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {step(cols,L.caller(p,xs,q,ys,limit,i,ls),g,m) ==
   gate(cols,i,H.bound(xs),L.caller(p,xs,q,ys,limit,i,ls),g,m) : W.Flow}:
  {==}

# The output index and the starting minimum are both i. A fresh row
# starts by writing i at curr[0], preserving all other histories.
def registers(+i:Nat,ls:W.Locals) -> W.Locals:
  +start : W.Locals = W.SetAt{9n,W.Long{i},ls}
  +stash : W.Locals = W.SetAt{28n,W.Frame{1040n},start}
  W.SetAt{10n,W.Long{i},W.SetAt{10n,W.Long{i},stash}}

def initial(i:Nat,g:D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}: D.Rows{a,b,W.WordAt{0n,i,c},x,y,z}

def spans(g:D.Grid) -> W.WordSpans:
  match g:
    case D.Rows{a,b,c,x,y,z}: I.rows(a,b,c,x,y,z)

def begin(i:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(A.run(Q.select(Q.outer(),0n,13n),W.SetAt{9n,W.Long{i},ls},g,m))

def done(+i:Nat,ls:W.Locals,g:D.Grid) -> W.Flow:
  W.Run{registers(i,ls),W.EmptyStack{},Y.state(spans(initial(i,g)))}

def stored(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {begin(i,L.caller(p,xs,q,ys,limit,i,ls),g,m) == done(i,L.caller(p,xs,q,ys,limit,i,ls),g) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def source(+i:Nat,+g:D.Grid) ->
  {X.write(U.table(D.curr(g)),i) == U.table(D.curr(initial(i,g))) : S.Value}:
  match g:
    case D.Rows{a,b,+c,x,y,z}: U.write(0n,c,i,{==})

def first(+i:Nat,+xs:List<&2,Nat>,ls:W.Locals,g:D.Grid) -> W.Flow:
  T.outcome(Y.CurrentA{},T.sub(Y.CurrentA{},i),xs,0n,registers(i,ls),spans(initial(i,g)))

def current(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {F.path(W.looped_within(N.code(Y.CurrentA{}),done(i,L.caller(p,xs,q,ys,limit,i,ls),g),m,3120n)) ==
   first(i,xs,L.caller(p,xs,q,ys,limit,i,ls),g) : W.Flow}:
  T.completed(Y.CurrentA{},i,p,xs,0n,registers(i,L.caller(p,xs,q,ys,limit,i,ls)),spans(initial(i,g)),m,{==},{==},{==})
