import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripFlow.bend as L
import ./TripCopy.bend as C
import ./TripSeed.bend as E

# Both loops range over exactly the indices 0 through |b| inclusive.
type Stage is Data:
  Seed{}
  Rotate{}

def loop(s: Stage) -> W.Code:
  match s:
    case Seed{}: Q.seed_loop()
    case Rotate{}: Q.copy_loop()

def core(s: Stage) -> W.Code:
  match s:
    case Seed{}: Q.seed()
    case Rotate{}: Q.rotate()

def counter(s: Stage) -> Nat:
  match s:
    case Seed{}: 6n
    case Rotate{}: 9n

def bound(s: Stage) -> Nat:
  match s:
    case Seed{}: 7n
    case Rotate{}: 10n

def variable(s: Stage) -> Nat:
  match s:
    case Seed{}: 8n
    case Rotate{}: 11n

def tail(s: Stage) -> W.Code:
  Q.select(loop(s),7n,5n)

def args(+s: Stage,j: Nat,n: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  D.input(p,xs,W.SetAt{counter(s),W.Long{j},W.SetAt{bound(s),W.Long{n},ls}})

def writes(s: Stage,j: Nat,g: D.Grid,ls: W.Locals) -> W.Locals:
  match s:
    case Seed{}: E.both(j,ls)
    case Rotate{}: C.current(j,g,ls)

def updated(s: Stage,j: Nat,g: D.Grid) -> D.Grid:
  match s:
    case Seed{}: E.end(j,g)
    case Rotate{}: C.end(j,g)

def done(+s: Stage,+j: Nat,+g: D.Grid,ls: W.Locals) -> W.Flow:
  W.Run{writes(s,j,g,ls),W.EmptyStack{},D.state(updated(s,j,g))}

def enter(+s: Stage,j: Nat,g: D.Grid,ls: W.Locals,m: Nat) -> W.Flow:
  A.run(core(s),A.enter(variable(s),j,ls),g,m)

def complete(+s: Stage,+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,
             fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {F.path(enter(s,j,g,ls,m)) == done(s,j,g,ls) : W.Flow}:
  match s g:
    case Seed{} D.Rows{a,b,c,x,y,z}: E.complete(j,D.Rows{a,b,c,x,y,z},ls,m,fit)
    case Rotate{} D.Rows{a,b,c,x,y,z}: C.complete(j,D.Rows{a,b,c,x,y,z},ls,m,fit)

def continuation(+s: Stage,j: Nat,g: D.Grid,ls: W.Locals,+m: Nat) -> W.Flow:
  F.path(W.looped_within(tail(s),W.leave(enter(s,j,g,ls,m)),m,3120n))

def exit(ls: W.Locals,g: D.Grid) -> W.Flow:
  W.Jump{1n,A.ready(ls),D.state(g)}

def step(s: Stage,ls: W.Locals,g: D.Grid,m: Nat) -> W.Flow:
  F.path(A.run(loop(s),A.ready(ls),g,m))

def header(+s: Stage,+j: Nat,+n: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid,+m: Nat) ->
  {step(s,args(s,j,n,p,xs,ls),g,m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(j,n)),exit(args(s,j,n,p,xs,ls),g),
             continuation(s,j,g,args(s,j,n,p,xs,ls),m)) : W.Flow}:
  match s:
    case Seed{}: {==}
    case Rotate{}: {==}

def pushed(+s: Stage,+j: Nat,g: D.Grid,ls: W.Locals) -> W.Locals:
  W.SetAt{counter(s),W.Long{S.sum(64n,j,1n)},writes(s,j,g,ls)}

def jump(+s: Stage,+j: Nat,+g: D.Grid,ls: W.Locals) -> W.Flow:
  W.Jump{0n,pushed(s,j,g,ls),D.state(updated(s,j,g))}

def finish(+s: Stage,+j: Nat,+n: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid,m: Nat) ->
  {F.path(W.looped_within(tail(s),done(s,j,g,args(s,j,n,p,xs,ls)),m,3120n)) ==
   jump(s,j,g,args(s,j,n,p,xs,ls)) : W.Flow}:
  match s:
    case Seed{}: {==}
    case Rotate{}: {==}

def next(+s: Stage,+j: Nat,+n: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid,+m: Nat,
         fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {continuation(s,j,g,args(s,j,n,p,xs,ls),m) == jump(s,j,g,args(s,j,n,p,xs,ls)) : W.Flow}:
  +locals = args(s,j,n,p,xs,ls)
  +body = enter(s,j,g,locals,m)
  +after = done(s,j,g,locals)
  %Equal.sym(W.Flow,continuation(s,j,g,locals,m),F.path(W.looped_within(tail(s),after,m,3120n)),
    L.exec(~W.round_start,10n,3120n,tail(s),W.leave(body),m,after,
      F.leave(body,after,complete(s,j,g,locals,m,fit)))) : {_ == jump(s,j,g,locals) : W.Flow}
  finish(s,j,n,p,xs,ls,g,m)

def refresh(+s: Stage,+j: Nat,+n: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+g: D.Grid) ->
  {W.new_round(32n,pushed(s,j,g,args(s,j,n,p,xs,ls))) ==
   A.ready(args(s,S.sum(64n,j,1n),n,p,xs,writes(s,j,g,args(s,j,n,p,xs,ls)))) : W.Locals}:
  match s:
    case Seed{}: {==}
    case Rotate{}: {==}
