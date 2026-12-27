import Base
import ./Bounds.bend as A
import ./Residue.bend as M
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticRows.bend as R
import ./DiagnosticFill.bend as D
import ./DiagnosticRepeat.bend as V
import ./TripFill.bend as T
import ./TripFlow.bend as L

# W.looped takes a fresh snapshot of all 32 locals before every
# round. Only the current temporary changes.
def history(i: Nat,+k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  match i:
    case 0n: R.seed(dst,Nat.mul(k,8n),ls)
    case 1n+j:
      +j = j
      R.stored(1n+j,I.address(k,j),W.new_round(32n,history(j,k,dst,ls)))

def ready(i: Nat,k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  W.new_round(32n,history(i,k,dst,ls))

def counter(i: Nat,k: Nat,dst: Nat,ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),29n) == D.cursor(i) : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def bound(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),28n) == W.Offset{65n} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: bound(j,k,dst,ls)

def place(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),27n) == W.Frame{Nat.mul(k,8n)} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: place(j,k,dst,ls)

def target(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),26n) == W.Frame{dst} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: target(j,k,dst,ls)

def value(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),6n) == W.Long{0n} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: value(j,k,dst,ls)

def done(+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  W.Jump{0n,ready(65n,k,dst,ls),R.live(V.rows(65n,k,rest))}

def after(n: Nat) -> W.Code:
  W.round_mark(32n,W.rounds_left(n,32n,Q.initialize()))

def continued(n: Nat,i: Nat,k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans,m: Nat) -> W.Flow:
  +i = i
  +k = k
  +locals = ready(i,k,dst,ls)
  F.path(W.looped_within(W.rounds_left(1n+n,32n,Q.initialize()),
    R.initialized(locals,V.rows(i,k,rest)),m,3120n))

def advance(+n: Nat,+locals: W.Locals,+here: W.WordSpans,+m: Nat,+outflow: W.Flow,
            ok: {T.enter(~W.round_start,10n,3120n,0n,locals,here,m) == outflow : W.Flow}) ->
  {F.path(W.looped_within(W.rounds_left(1n+n,32n,Q.initialize()),R.initialized(locals,here),m,3120n)) ==
   F.path(W.looped_within(after(n),W.leave(outflow),m,3120n)) : W.Flow}:
  +raw = W.looped_within(Q.initialize(),R.initialized(locals,here),m,3120n)
  +end = W.leave(outflow)
  +a = F.path(W.looped_within(after(n),W.leave(raw),m,3120n))
  +b = F.path(W.looped_within(after(n),F.path(end),m,3120n))
  +c = F.path(W.looped_within(after(n),end,m,3120n))
  Equal.trans(W.Flow,a,b,c,
    L.exec(~W.round_start,10n,3120n,after(n),W.leave(raw),m,F.path(end),F.leave(raw,outflow,ok)),
    Equal.sym(W.Flow,c,b,L.through(~W.round_start,10n,3120n,after(n),end,m)))

def out(+k: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat) ->
  {continued(0n,65n,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}:
  +locals = ready(65n,k,dst,ls)
  +here = V.rows(65n,k,rest)
  +exit : W.Flow = W.Jump{1n,locals,R.live(here)}
  advance(0n,locals,here,m,exit,
    T.header(~W.round_start,10n,3120n,65n,locals,here,m,counter(65n,k,dst,ls),bound(65n,k,dst,ls)))

def update(+n: Nat,+i: Nat,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
           size: {I.top(k,spare) == 3120n : Nat},fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {continued(1n+n,i,k,dst,ls,rest,m) == continued(n,1n+i,k,dst,ls,rest,m) : W.Flow}:
  +locals = ready(i,k,dst,ls)
  +state = V.rows(i,k,rest)
  +jump : W.Flow = W.Jump{0n,history(1n+i,k,dst,ls),R.live(V.rows(1n+i,k,rest))}
  advance(1n+n,locals,state,m,jump,
    T.turn(~W.round_start,10n,3120n,k,spare,i,locals,V.zeroes(i),rest,m,counter(i,k,dst,ls),bound(i,k,dst,ls),
      place(i,k,dst,ls),value(i,k,dst,ls),size,fit,
      T.resolver(I.address(k,i),locals,state,m)))

def repeat(n: Nat,+i: Nat,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
           +size: {I.top(k,spare) == 3120n : Nat},+ends: {Nat.add(i,n) == 65n : Nat}) ->
  {continued(n,i,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}:
  match n:
    case 0n:
      %Equal.sym(Nat,i,65n,Equal.trans(Nat,i,Nat.add(i,0n),65n,Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)) :
        {continued(0n,_,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}
      out(k,dst,ls,rest,m)
    case 1n+j:
      +j = j
      +fit : {Nat.is_lt(i,65n) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool}
        M.more(i,j)
      Equal.trans(W.Flow,continued(1n+j,i,k,dst,ls,rest,m),continued(j,1n+i,k,dst,ls,rest,m),done(k,dst,ls,rest),
        update(j,i,k,spare,dst,ls,rest,m,size,fit),
        repeat(j,1n+i,k,spare,dst,ls,rest,m,size,
          Equal.trans(Nat,1n+Nat.add(i,j),Nat.add(i,1n+j),65n,
            Equal.sym(Nat,Nat.add(i,1n+j),1n+Nat.add(i,j),A.right_succ(i,j)),ends)))

# The generated target emits one literal trip count for each initializer.
def loop_code() -> W.Code:
  W.with_trips(V.loop_code(),32n,W.Trip{Nat.add(65n,1n),W.NoTrips{},W.NoTrips{}},W.NoCallee{})

def finished(+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
             size: {I.top(k,spare) == 3120n : Nat}) ->
  {F.path(W.looped_within(loop_code(),V.start(k,dst,ls,rest),m,3120n)) == done(k,dst,ls,rest) : W.Flow}:
  repeat(65n,0n,k,spare,dst,ls,rest,m,size,{==})
