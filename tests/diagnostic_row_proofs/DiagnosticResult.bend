import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./DiagnosticRotate.bend as R
import ./DiagnosticCopy.bend as C

# The exact curr[j] store and final prev[n] read. Both prove the whole
# resulting flow, including all locals and the state of the frame.
def after(j: Nat,v: Nat,g: D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}:
      D.Rows{a,b,W.WordAt{Nat.mul(j,8n),v,c},x,y,z}

def start(j: Nat,v: Nat,ls: W.Locals) -> W.Locals:
  D.bases(W.SetAt{15n,W.Long{v},W.SetAt{13n,W.Long{j},ls}})

def done(+j: Nat,+v: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{v},W.SetAt{30n,W.Frame{I.address(130n,j)},start(j,v,ls)}}

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.limited_in(code,f,m,10n,3120n))

def update(+j: Nat,+v: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {F.path(D.run(Q.save(),start(j,v,ls),g,m)) == U.stored(done(j,v,ls),C.rows(after(j,v,g))) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +before = C.rows(here)
      +next = C.rows(after(j,v,here))
      +local = start(j,v,ls)
      +new = done(j,v,ls)
      +from = Q.select(Q.save(),8n,8n)
      +at = I.address(130n,j)
      +initial = F.path(D.run(Q.save(),local,here,m))
      +ready = run(from,I.computed(at,3120n,before,local),m)
      stored = U.curr_write(j,v,new,m,a,b,c,x,y,z,fit)
      %Equal.sym(W.Flow,initial,ready,C.address(from,130n,j,local,before,m,
        I.curr(j,local,m,a,b,c,x,y,z,U.valid(j,fit)))) : {_ == U.stored(new,next) : W.Flow}
      C.write(W.End{},at,v,new,before,next,m,stored)

def save(+j: Nat,+v: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {R.save(j,v,g,ls,m) == Some{R.stored(g,Nat.mul(j,8n),v)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +before = F.path(D.run(Q.save(),start(j,v,ls),here,m))
      +end = U.stored(done(j,v,ls),C.rows(after(j,v,here)))
      %Equal.sym(W.Flow,before,end,update(j,v,here,ls,m,fit)) :
        {R.finished(_) == Some{R.stored(here,Nat.mul(j,8n),v)} : Maybe<&2,W.State>}
      {==}

def input(j: Nat,ls: W.Locals) -> W.Locals:
  D.bases(W.SetAt{5n,W.Long{j},ls})

def result(+j: Nat,+g: D.Grid,ls: W.Locals) -> W.Flow:
  W.Jump{0n,W.SetAt{3n,W.Long{C.value_a(j,g)},input(j,ls)},D.state(g)}

def answer(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {F.path(D.run(Q.answer(),input(j,ls),g,m)) == result(j,g,ls) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +before = C.rows(here)
      +local = input(j,ls)
      +from = Q.select(Q.answer(),8n,5n)
      +tail = Q.select(Q.answer(),11n,2n)
      +at = I.address(65n,j)
      +initial = F.path(D.run(Q.answer(),local,here,m))
      +ready = run(from,I.computed(at,3120n,before,local),m)
      loaded = U.prev_read(j,0n,local,m,a,b,c,x,y,z,fit)
      %Equal.sym(W.Flow,initial,ready,C.address(from,65n,j,local,before,m,
        I.prev(j,local,m,a,b,c,x,y,z,U.valid(j,fit)))) : {_ == result(j,here,ls) : W.Flow}
      C.read(tail,at,C.value_a(j,here),local,before,m,loaded)
