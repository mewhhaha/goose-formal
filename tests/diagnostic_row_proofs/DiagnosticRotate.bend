import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D

# A store proof observes the whole frame. A trap, a branch, or unfinished
# operands cannot satisfy the postcondition.
def finished(f: W.Flow) -> Maybe<&2,W.State>:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: Some{st}
    case _: None{}

def frame(code: W.Code,ls: W.Locals,g: D.Grid,m: Nat) -> Maybe<&2,W.State>:
  finished(F.path(D.run(code,D.bases(ls),g,m)))

def seeded(+at: Nat,+j: Nat,+g: D.Grid) -> W.State:
  D.replace(g,W.WordAt{at,j,D.prev2(g)},W.WordAt{at,j,D.prev(g)},D.curr(g))

def seed(j: Nat,g: D.Grid,ls: W.Locals,m: Nat) -> Maybe<&2,W.State>:
  frame(Q.seed(),W.SetAt{8n,W.Long{j},ls},g,m)

def first_seed(+g: D.Grid,ls: W.Locals,m: Nat) ->
  {seed(0n,g,ls,m) == Some{seeded(0n,0n,g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def last_seed(+g: D.Grid,ls: W.Locals,m: Nat) ->
  {seed(64n,g,ls,m) == Some{seeded(512n,64n,g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def stored(+g: D.Grid,at: Nat,v: Nat) -> W.State:
  D.replace(g,D.prev2(g),D.prev(g),W.WordAt{at,v,D.curr(g)})

def start_row(+i: Nat,+g: D.Grid,ls: W.Locals,m: Nat) ->
  {frame(Q.preamble(),W.SetAt{9n,W.Long{i},ls},g,m) ==
   Some{stored(g,0n,i)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def save(j: Nat,best: Nat,g: D.Grid,ls: W.Locals,m: Nat) -> Maybe<&2,W.State>:
  frame(Q.save(),W.SetAt{15n,W.Long{best},W.SetAt{13n,W.Long{j},ls}},g,m)

def first_cell(+best: Nat,+g: D.Grid,ls: W.Locals,m: Nat) ->
  {save(1n,best,g,ls,m) == Some{stored(g,8n,best)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def last_cell(+best: Nat,+g: D.Grid,ls: W.Locals,m: Nat) ->
  {save(64n,best,g,ls,m) == Some{stored(g,512n,best)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

# Both source values come from the incoming grid. Assigning prev first
# would put the new row into prev2 and invalidate this equation.
def rotated(+at: Nat,+g: D.Grid) -> W.State:
  a : W.WordWrites = W.WordAt{at,W.word_value(at,D.prev(g)),D.prev2(g)}
  b : W.WordWrites = W.WordAt{at,W.word_value(at,D.curr(g)),D.prev(g)}
  D.replace(g,a,b,D.curr(g))

def rotate(j: Nat,g: D.Grid,ls: W.Locals,m: Nat) -> Maybe<&2,W.State>:
  frame(Q.rotate(),W.SetAt{11n,W.Long{j},ls},g,m)

def first_copy(+g: D.Grid,ls: W.Locals,m: Nat) ->
  {rotate(0n,g,ls,m) == Some{rotated(0n,g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def last_copy(+g: D.Grid,ls: W.Locals,m: Nat) ->
  {rotate(64n,g,ls,m) == Some{rotated(512n,g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def past(+g: D.Grid,ls: W.Locals,m: Nat) ->
  {F.path(D.run(Q.rotate(),D.bases(W.SetAt{11n,W.Long{65n},ls}),g,m)) == W.Trap{} : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def answer(+g: D.Grid,+ls: W.Locals,m: Nat) ->
  {F.path(D.run(Q.answer(),D.bases(W.SetAt{5n,W.Long{64n},ls}),g,m)) ==
   W.Jump{0n,W.SetAt{3n,W.Long{W.word_value(512n,D.prev(g))},D.bases(W.SetAt{5n,W.Long{64n},ls})},D.state(g)} : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}
