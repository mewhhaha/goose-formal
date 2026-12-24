import Base
import ./SelectedFlow.bend as F
import ./Trail.bend as T
import ./Trek.bend as K
import ./Wasm.bend as W

# Follow a loop of a body that places rows in index arrays. Every visit
# starts from the same locals, apart from the loop's counters. So one route
# through the loop's body is a lemma about any visit, and an induction over
# the visits gives the flow behind the loop.
def visit(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, +start: W.Flow, +m: Nat, +budget: Nat) -> W.Flow:
  K.run(~handle,body,start,m,0n,0n,budget)

def Goes(l: W.Lap, counters: List<&2,Nat>, +scope: W.Locals, next: W.Flow) -> Type:
  match l:
    case W.Onto{ls,st}: {W.Run{W.note_carry(counters,ls,scope),W.EmptyStack{},st} == next : W.Flow}
    case W.Off{f}: Empty
    case W.Strayed{}: Empty

def observe(f: W.Flow) -> {W.note_lap(f) == W.note_lap(F.path(f)) : W.Lap}:
  match f:
    case W.Fork{True{},yes,no}: observe(yes)
    case W.Fork{False{},yes,no}: observe(no)
    case W.Run{ls,s,st}: {==}
    case W.Jump{0n,ls,st}: {==}
    case W.Jump{1n+d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def Onward(+counters: List<&2,Nat>, +scope: W.Locals, +next: W.Flow) -> @+g: W.Flow -> K.Route -> Type:
  +g => r => Goes(W.note_lap(g),counters,scope,next)

def Leaves(+goal: W.Flow) -> @+g: W.Flow -> K.Route -> Type:
  +g => r => {W.note_lap(g) == W.Off{goal} : W.Lap}

def Onto(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, r: K.Route, start: W.Flow, +m: Nat, +budget: Nat,
         +counters: List<&2,Nat>, +scope: W.Locals, +next: W.Flow) -> Type:
  +f = start
  K.Path(~handle,body,T.held(f),r,T.bit(f),f,m,0n,0n,budget,Onward(counters,scope,next))

def Out(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, r: K.Route, start: W.Flow, +m: Nat, +budget: Nat, +goal: W.Flow) -> Type:
  +f = start
  K.Path(~handle,body,T.held(f),r,T.bit(f),f,m,0n,0n,budget,Leaves(goal))

# A visit that starts the next one.
def onto(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, r: K.Route, +start: W.Flow, +m: Nat, +budget: Nat,
         +counters: List<&2,Nat>, +scope: W.Locals, +next: W.Flow, ok: Onto(~handle,body,r,start,m,budget,counters,scope,next)) ->
  Goes(W.note_lap(visit(~handle,body,start,m,budget)),counters,scope,next):
  +end = visit(~handle,body,start,m,budget)
  %Equal.sym(W.Lap,W.note_lap(end),W.note_lap(F.path(end)),observe(end)) : Goes(_,counters,scope,next)
  K.along(~handle,body,T.held(start),r,T.bit(start),start,m,0n,0n,budget,Onward(counters,scope,next),Goes(W.note_lap(F.path(end)),counters,scope,next),t => out => out,{==},{==},ok)

# A visit that leaves the loop.
def out(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, r: K.Route, +start: W.Flow, +m: Nat, +budget: Nat, +goal: W.Flow,
        ok: Out(~handle,body,r,start,m,budget,goal)) -> {W.note_lap(visit(~handle,body,start,m,budget)) == W.Off{goal} : W.Lap}:
  +end = visit(~handle,body,start,m,budget)
  %Equal.sym(W.Lap,W.note_lap(end),W.note_lap(F.path(end)),observe(end)) : {_ == W.Off{goal} : W.Lap}
  K.along(~handle,body,T.held(start),r,T.bit(start),start,m,0n,0n,budget,Leaves(goal),{W.note_lap(F.path(end)) == W.Off{goal} : W.Lap},t => out => out,{==},{==},ok)

def again(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, l: W.Lap, +k: Nat, +body: W.Code, +counters: List<&2,Nat>, +scope: W.Locals, +m: Nat, +budget: Nat, +next: W.Flow,
          ok: Goes(l,counters,scope,next)) ->
  {W.note_laps(~handle,1n+k,l,body,counters,scope,m,budget) == W.note_laps(~handle,k,W.note_lap(visit(~handle,body,next,m,budget)),body,counters,scope,m,budget) : W.Flow}:
  match l:
    case W.Onto{+ls,+st}:
      %ok : {W.note_laps(~handle,1n+k,W.Onto{ls,st},body,counters,scope,m,budget) == W.note_laps(~handle,k,W.note_lap(visit(~handle,body,_,m,budget)),body,counters,scope,m,budget) : W.Flow}
      {==}
    case W.Off{+f}: Empty.absurd({W.note_laps(~handle,1n+k,W.Off{f},body,counters,scope,m,budget) == W.note_laps(~handle,k,W.note_lap(visit(~handle,body,next,m,budget)),body,counters,scope,m,budget) : W.Flow},ok)
    case W.Strayed{}: Empty.absurd({W.note_laps(~handle,1n+k,W.Strayed{},body,counters,scope,m,budget) == W.note_laps(~handle,k,W.note_lap(visit(~handle,body,next,m,budget)),body,counters,scope,m,budget) : W.Flow},ok)

def rested(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, k: Nat, +body: W.Code, +counters: List<&2,Nat>, +scope: W.Locals, +m: Nat, +budget: Nat, +goal: W.Flow) ->
  {W.note_laps(~handle,k,W.Off{goal},body,counters,scope,m,budget) == goal : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def off(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +l: W.Lap, +k: Nat, +body: W.Code, +counters: List<&2,Nat>, +scope: W.Locals, +m: Nat, +budget: Nat, +goal: W.Flow,
        ok: {l == W.Off{goal} : W.Lap}) -> {W.note_laps(~handle,k,l,body,counters,scope,m,budget) == goal : W.Flow}:
  %Equal.sym(W.Lap,l,W.Off{goal},ok) : {W.note_laps(~handle,k,_,body,counters,scope,m,budget) == goal : W.Flow}
  rested(~handle,k,body,counters,scope,m,budget,goal)
