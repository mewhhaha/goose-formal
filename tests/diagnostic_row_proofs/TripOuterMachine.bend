import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripFlow.bend as L
import ./TripHead.bend as H
import ./TripInitial.bend as I
import ./TripStart.bend as B
import ./TripCaller.bend as C
import ./TripStanding.bend as N
import ./TripLocals.bend as V

# Always observe the entire continuation. Crossing the loop on a
# cutoff must skip the indexed load, then restore the caller frame.
def value(f:W.Flow,+m:Nat) -> S.Value:
  C.returns(I.go(Q.answer(),W.leave(f),m),m)

def code(t:Nat,cols:Nat) -> W.Code:
  W.rounds_left(t,32n,B.body(cols))

def marker(t:Nat,cols:Nat) -> W.Code:
  W.round_mark(32n,code(t,cols))

def run(t:Nat,cols:Nat,ls:W.Locals,g:D.Grid,+m:Nat) -> S.Value:
  value(A.run(code(t,cols),ls,g,m),m)

def move(t:Nat,cols:Nat,f:W.Flow,+m:Nat) -> S.Value:
  value(I.go(marker(t,cols),W.leave(f),m),m)

def through(+c:W.Code,+f:W.Flow,+out:W.Flow,+m:Nat,ok:{F.path(f) == out : W.Flow}) ->
  {I.go(c,W.leave(f),m) == I.go(c,W.leave(out),m) : W.Flow}:
  +a = I.go(c,W.leave(f),m)
  +end = W.leave(out)
  +b = I.go(c,F.path(end),m)
  +d = I.go(c,end,m)
  Equal.trans(W.Flow,a,b,d,
    L.exec(~W.round_start,10n,3120n,c,W.leave(f),m,F.path(end),F.leave(f,out,ok)),
    Equal.sym(W.Flow,d,b,L.through(~W.round_start,10n,3120n,c,end,m)))

def selected(+f:W.Flow,+m:Nat) ->
  {value(f,m) == value(F.path(f),m) : S.Value}:
  %through(Q.answer(),f,F.path(f),m,{==}) :
    {value(f,m) == C.returns(_,m) : S.Value}
  {==}

def advance(+t:Nat,+cols:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:W.Flow,ok:{H.step(cols,ls,g,m) == out : W.Flow}) ->
  {run(1n+t,cols,ls,g,m) == move(t,cols,out,m) : S.Value}:
  +f = A.run(B.body(cols),ls,g,m)
  +tail = marker(t,cols)
  %through(tail,f,out,m,ok) : {run(1n+t,cols,ls,g,m) == value(_,m) : S.Value}
  selected(W.looped_within(tail,W.leave(f),m,3120n),m)

def progress(+cols:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:W.Flow,
             ok:{F.path(H.enter(cols,i,ls,g,m)) == out : W.Flow}) ->
  {H.progress(cols,i,ls,g,m) == I.go(H.tail(),W.leave(out),m) : W.Flow}:
  through(H.tail(),H.enter(cols,i,ls,g,m),out,m,ok)

def written(i:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{N.sum(i)},ls}

def copied(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+key:W.Slot,+j:Nat,+ls:W.Locals,
           +g:D.Grid,+m:Nat) ->
  {I.go(H.tail(),W.leave(N.actual(p,xs,q,ys,limit,i,N.Copied{key,j,ls,g})),m) ==
   W.Jump{0n,written(i,N.loaded(p,xs,q,ys,limit,i,key,j,ls)),D.state(g)} : W.Flow}:
  {==}

def ready(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+key:W.Slot,+j:Nat,+ls:W.Locals) ->
  {W.new_round(32n,written(i,N.loaded(p,xs,q,ys,limit,i,key,j,ls))) ==
   V.caller(p,xs,q,ys,limit,N.sum(i),written(i,N.loaded(p,xs,q,ys,limit,i,key,j,ls))) : W.Locals}:
  {==}

def jump(+t:Nat,+cols:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {move(t,cols,W.Jump{0n,ls,D.state(g)},m) == run(t,cols,W.new_round(32n,ls),g,m) : S.Value}:
  +f = A.run(code(t,cols),W.new_round(32n,ls),g,m)
  Equal.sym(S.Value,value(f,m),value(F.path(f),m),selected(f,m))
