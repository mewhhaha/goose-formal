import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripCopy.bend as C
import ./CodeJoin.bend as J
import ./TripLoad.bend as L

def fetch(+r: Rows.Row,+sub: Nat,g: D.Grid,ls: W.Locals,m: Nat,next: W.Code) -> W.Flow:
  L.checked(Rows.base(r),sub,Cells.pins(r,sub,ls),C.rows(g),m,next)

def found(+r: Rows.Row,+j: Nat,+g: D.Grid,ls: W.Locals,m: Nat,next: W.Code) -> W.Flow:
  L.run(next,U.loaded(Rows.value(r,j,g),Cells.pins(r,j,ls),C.rows(g)),m)

def load(+r: Rows.Row,+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+next: W.Code,
         fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {fetch(r,Cells.slot(r,j),g,ls,m,next) == found(r,j,g,ls,m,next) : W.Flow}:
  %Equal.sym(Nat,Cells.slot(r,j),j,Cells.predecessor(r,j)) :
    {fetch(r,_,g,ls,m,next) == found(r,j,g,ls,m,next) : W.Flow}
  L.loaded(r,j,g,Cells.pins(r,j,ls),m,next,fit)

def reg(r:Rows.Row) -> Nat:
  match r:
    case Rows.Prev2{}: 23n
    case Rows.Prev{}: 24n
    case Rows.Curr{}: 25n

def base(r:Rows.Row) -> W.Slot:
  match r:
    case Rows.Prev2{}: W.Frame{0n}
    case Rows.Prev{}: W.Frame{520n}
    case Rows.Curr{}: W.Frame{1040n}

def in_frame(r:Rows.Row,ls:W.Locals) -> W.Locals:
  match r:
    case Rows.Prev2{}: W.SetAt{30n,W.Frame{0n},ls}
    case Rows.Prev{}: W.SetAt{31n,W.Frame{520n},ls}
    case Rows.Curr{}: W.SetAt{31n,W.Frame{1040n},ls}

# Keep the entire resolver call and both loads. The same 20 instructions
# appear a second time when the new value is strictly smaller.
def chunk(r:Rows.Row,index:Nat,n:Nat,after:W.Code) -> W.Code:
  J.emit(J.prefix(Q.select(Cells.body(r),index,n)),after)

def from(+r:Rows.Row,rest:W.Code,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(chunk(r,0n,20n,rest),W.Run{ls,W.EmptyStack{},D.state(g)},m)

def frame(r:Rows.Row,rest:W.Code,ls:W.Locals,g:D.Grid,m:Nat,v:W.Slot) -> W.Flow:
  L.run(chunk(r,1n,19n,rest),W.push(v,ls,W.EmptyStack{},D.state(g)),m)

def key(+r:Rows.Row,rest:W.Code,ls:W.Locals,g:D.Grid,m:Nat,v:W.Slot) -> W.Flow:
  L.run(chunk(r,5n,15n,rest),W.push(v,in_frame(r,ls),W.EmptyStack{},D.state(g)),m)

def initial(+r:Rows.Row,+rest:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {from(r,rest,ls,g,m) == frame(r,rest,ls,g,m,W.get(ls,reg(r))) : W.Flow}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def pushed(+r:Rows.Row,+rest:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {frame(r,rest,ls,g,m,base(r)) == key(r,rest,ls,g,m,W.get(ls,13n)) : W.Flow}:
  match r g:
    case Rows.Prev2{} D.Rows{a,b,c,x,y,z}: {==}
    case Rows.Prev{} D.Rows{a,b,c,x,y,z}: {==}
    case Rows.Curr{} D.Rows{a,b,c,x,y,z}: {==}

def directed(+r:Rows.Row,+rest:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat,+j:Nat) ->
  {key(r,rest,ls,g,m,W.Long{Cells.column(r,j)}) == fetch(r,Cells.slot(r,j),g,ls,m,rest) : W.Flow}:
  match r g:
    case Rows.Prev2{} D.Rows{a,b,c,x,y,z}: {==}
    case Rows.Prev{} D.Rows{a,b,c,x,y,z}: {==}
    case Rows.Curr{} D.Rows{a,b,c,x,y,z}: {==}

def fetched(+r:Rows.Row,+rest:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat,+j:Nat,
            pointer:{W.get(ls,reg(r)) == base(r) : W.Slot},
            pos:{W.get(ls,13n) == W.Long{Cells.column(r,j)} : W.Slot},
            fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {from(r,rest,ls,g,m) == found(r,j,g,ls,m,rest) : W.Flow}:
  +goal = found(r,j,g,ls,m,rest)
  +a = frame(r,rest,ls,g,m,W.get(ls,reg(r)))
  +b = frame(r,rest,ls,g,m,base(r))
  +c = key(r,rest,ls,g,m,W.get(ls,13n))
  %Equal.sym(W.Flow,from(r,rest,ls,g,m),a,initial(r,rest,ls,g,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,reg(r)),base(r),pointer) : {frame(r,rest,ls,g,m,_) == goal : W.Flow}
  %Equal.sym(W.Flow,b,c,pushed(r,rest,ls,g,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{Cells.column(r,j)},pos) : {key(r,rest,ls,g,m,_) == goal : W.Flow}
  Equal.trans(W.Flow,key(r,rest,ls,g,m,W.Long{Cells.column(r,j)}),fetch(r,Cells.slot(r,j),g,ls,m,rest),goal,
    directed(r,rest,ls,g,m,j),load(r,j,g,ls,m,rest,fit))

def split(+r:Rows.Row) ->
  {Cells.body(r) == chunk(r,0n,20n,Cells.tail(r)) : W.Code}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def again(+r:Rows.Row) ->
  {Q.select(Cells.tail(r),5n,28n) == chunk(r,0n,20n,Cells.final(r)) : W.Code}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}
