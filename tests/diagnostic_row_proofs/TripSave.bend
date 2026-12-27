import Base
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./DiagnosticIndex.bend as I
import ./TripLoad.bend as L
import ./TripCopy.bend as P
import ./TripPending.bend as C

# The checked address is based at the start of curr. The compiler
# reuses local 13 for the data only after saving the address in 30.
def at(n:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(Q.save(),n,16n),f,m)

def base(ls:W.Locals,rows:W.WordSpans,m:Nat,v:W.Slot) -> W.Flow:
  at(1n,W.push(v,ls,W.EmptyStack{},U.live(rows)),m)

def index(ls:W.Locals,rows:W.WordSpans,m:Nat,v:W.Slot) -> W.Flow:
  at(4n,W.push(v,ls,W.Push{W.Frame{1040n},W.EmptyStack{}},U.live(rows)),m)

def first(+ls:W.Locals,+rows:W.WordSpans,+m:Nat,ptr:{W.get(ls,25n) == W.Frame{1040n} : W.Slot}) ->
  {L.run(Q.save(),U.stored(ls,rows),m) == index(ls,rows,m,W.get(ls,13n)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,25n),W.Frame{1040n},ptr) :
    {base(ls,rows,m,_) == index(ls,rows,m,W.get(ls,13n)) : W.Flow}
  {==}

def address(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {index(ls,P.rows(g),m,W.Long{j}) == at(8n,I.computed(I.address(130n,j),3120n,P.rows(g),ls),m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      P.address(Q.select(Q.save(),8n,16n),130n,j,ls,I.rows(a,b,c,x,y,z),m,
        I.curr(j,ls,m,a,b,c,x,y,z,U.valid(j,fit)))

def holding(j:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{30n,W.Frame{I.address(130n,j)},ls}

def value(j:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,v:W.Slot) -> W.Flow:
  at(10n,W.push(v,holding(j,ls),W.EmptyStack{},U.live(rows)),m)

def saved(j:Nat,v:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{v},holding(j,ls)}

def write(+j:Nat,+v:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {value(j,ls,P.rows(g),m,W.Long{v}) == U.stored(saved(j,v,ls),P.rows(C.updated(g,j,v))) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +out = saved(j,v,ls)
      +next = I.rows(a,b,W.WordAt{Nat.mul(j,8n),v,c},x,y,z)
      P.write(W.End{},I.address(130n,j),v,out,I.rows(a,b,c,x,y,z),next,m,U.curr_write(j,v,out,m,a,b,c,x,y,z,fit))

def complete(+j:Nat,+v:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             ptr:{W.get(ls,25n) == W.Frame{1040n} : W.Slot},
             key:{W.get(ls,13n) == W.Long{j} : W.Slot},
             term:{W.get(ls,15n) == W.Long{v} : W.Slot},
             +fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(Q.save(),U.stored(ls,P.rows(g)),m) == U.stored(saved(j,v,ls),P.rows(C.updated(g,j,v))) : W.Flow}:
  +rows = P.rows(g)
  +end = U.stored(saved(j,v,ls),P.rows(C.updated(g,j,v)))
  %Equal.sym(W.Flow,L.run(Q.save(),U.stored(ls,rows),m),index(ls,rows,m,W.get(ls,13n)),first(ls,rows,m,ptr)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{j},key) :
    {index(ls,rows,m,_) == end : W.Flow}
  %Equal.sym(W.Flow,index(ls,rows,m,W.Long{j}),at(8n,I.computed(I.address(130n,j),3120n,rows,ls),m),
    address(j,ls,g,m,fit)) : {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{v},term) :
    {value(j,ls,rows,m,_) == end : W.Flow}
  write(j,v,ls,g,m,fit)
