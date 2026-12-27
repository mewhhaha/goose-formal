import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./DiagnosticRotate.bend as R
import ./DiagnosticCopy.bend as C

# The seed block writes prev before prev2. The address and load/store
# bounds below quantify over j and over all six distinct histories.
def after(+j: Nat,g: D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}:
      D.Rows{a,W.WordAt{Nat.mul(j,8n),j,b},c,x,y,z}

def end(+j: Nat,g: D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}:
      +off = Nat.mul(j,8n)
      D.Rows{W.WordAt{off,j,a},W.WordAt{off,j,b},c,x,y,z}

def checked(j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{26n,W.Frame{520n},D.bases(W.SetAt{8n,W.Long{j},ls})}

def saved(+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Long{j},W.SetAt{26n,W.Frame{I.address(65n,j)},checked(j,ls)}}

def both(+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{26n,W.Frame{I.address(0n,j)},saved(j,ls)}

def from(n: Nat) -> W.Code:
  Q.select(Q.seed(),n,36n)

def at(n: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.limited_in(from(n),f,m,10n,3120n))

def step(n: Nat,+j: Nat,+g: D.Grid,ls: W.Locals,m: Nat) -> W.Flow:
  match n:
    case 0n: F.path(D.run(Q.seed(),D.bases(W.SetAt{8n,W.Long{j},ls}),g,m))
    case 1n: at(14n,I.computed(I.address(65n,j),3120n,C.rows(g),checked(j,ls)),m)
    case 2n: at(22n,U.stored(saved(j,ls),C.rows(after(j,g))),m)
    case 3n: at(30n,I.computed(I.address(0n,j),3120n,C.rows(after(j,g)),saved(j,ls)),m)
    case _: U.stored(both(j,ls),C.rows(end(j,g)))

def prev_address(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(0n,j,g,ls,m) == step(1n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +args : W.Stack = W.Push{W.Scaled{j,8n},W.Push{W.Frame{520n},W.EmptyStack{}}}
      +run = at(14n,W.step_with(W.Add32{},args,checked(j,ls),D.state(here),m,0n),m)
      %Equal.sym(Bool,Nat.is_ge(j,65n),False{},C.below(j,fit)) :
        {Bool.pick(W.Flow,_,W.Trap{},run) == step(1n,j,here,ls,m) : W.Flow}
      C.address(from(14n),65n,j,checked(j,ls),I.rows(a,b,c,x,y,z),m,
        I.prev(j,checked(j,ls),m,a,b,c,x,y,z,U.valid(j,fit)))

def prev_write(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(1n,j,g,ls,m) == step(2n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = saved(j,ls)
      stored = U.prev_write(j,j,new,m,a,b,c,x,y,z,fit)
      C.write(from(22n),I.address(65n,j),j,new,C.rows(here),C.rows(after(j,here)),m,stored)

def prev2_address(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(2n,j,g,ls,m) == step(3n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = saved(j,ls)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),j,b}
      C.address(from(30n),0n,j,new,C.rows(after(j,here)),m,
        I.prev2(j,new,m,a,updated,c,x,y,z,U.valid(j,fit)))

def prev2_write(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(3n,j,g,ls,m) == step(4n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = both(j,ls)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),j,b}
      stored = U.prev2_write(j,j,new,m,a,updated,c,x,y,z,fit)
      C.write(W.End{},I.address(0n,j),j,new,C.rows(after(j,here)),C.rows(end(j,here)),m,stored)

def complete(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(0n,j,g,ls,m) == step(4n,j,g,ls,m) : W.Flow}:
  +done = step(4n,j,g,ls,m)
  %Equal.sym(W.Flow,step(0n,j,g,ls,m),step(1n,j,g,ls,m),prev_address(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(1n,j,g,ls,m),step(2n,j,g,ls,m),prev_write(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(2n,j,g,ls,m),step(3n,j,g,ls,m),prev2_address(j,g,ls,m,fit)) : {_ == done : W.Flow}
  prev2_write(j,g,ls,m,fit)

def seed(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {R.seed(j,g,ls,m) == Some{R.seeded(Nat.mul(j,8n),j,g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      %Equal.sym(W.Flow,step(0n,j,here,ls,m),step(4n,j,here,ls,m),complete(j,here,ls,m,fit)) :
        {R.finished(_) == Some{R.seeded(Nat.mul(j,8n),j,here)} : Maybe<&2,W.State>}
      {==}
