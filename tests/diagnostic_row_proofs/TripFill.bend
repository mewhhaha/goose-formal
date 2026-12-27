import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticRows.bend as R

import ./TripFlow.bend as L
import ./DiagnosticFill.bend as D

def run(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,start: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(L.inner(~handler,limit,budget,D.tail(start),f,m))

def enter(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,n: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  run(~handler,limit,budget,n,R.initialized(ls,rows),m)

def header(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
           count: {W.get(ls,29n) == D.cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot}) ->
  {enter(~handler,limit,budget,0n,ls,rows,m) ==
   Bool.pick(W.Flow,Nat.is_ge(B.low(32n,i),65n),W.Jump{1n,ls,R.live(rows)},enter(~handler,limit,budget,4n,ls,rows,m)) : W.Flow}:
  match i:
    case 0n:
      %Equal.sym(W.Slot,W.get(ls,29n),D.cursor(0n),count) :
        {run(~handler,limit,budget,1n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == enter(~handler,limit,budget,4n,ls,rows,m) : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,28n),W.Offset{65n},bound) :
        {run(~handler,limit,budget,2n,W.push(_,ls,W.Push{D.cursor(0n),W.EmptyStack{}},R.live(rows)),m) == enter(~handler,limit,budget,4n,ls,rows,m) : W.Flow}
      {==}
    case 1n+j:
      +j = j
      +done = Bool.pick(W.Flow,Nat.is_ge(B.low(32n,1n+j),65n),W.Jump{1n,ls,R.live(rows)},enter(~handler,limit,budget,4n,ls,rows,m))
      %Equal.sym(W.Slot,W.get(ls,29n),D.cursor(1n+j),count) :
        {run(~handler,limit,budget,1n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,28n),W.Offset{65n},bound) :
        {run(~handler,limit,budget,2n,W.push(_,ls,W.Push{D.cursor(1n+j),W.EmptyStack{}},R.live(rows)),m) == done : W.Flow}
      {==}

def open_cell(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
              count: {W.get(ls,29n) == D.cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot},
              +fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {enter(~handler,limit,budget,0n,ls,rows,m) == enter(~handler,limit,budget,4n,ls,rows,m) : W.Flow}:
  %Equal.sym(W.Flow,enter(~handler,limit,budget,0n,ls,rows,m),
    Bool.pick(W.Flow,Nat.is_ge(B.low(32n,i),65n),W.Jump{1n,ls,R.live(rows)},enter(~handler,limit,budget,4n,ls,rows,m)),
    header(~handler,limit,budget,i,ls,rows,m,count,bound)) : {_ == enter(~handler,limit,budget,4n,ls,rows,m) : W.Flow}
  %Equal.sym(Bool,Nat.is_ge(B.low(32n,i),65n),False{},D.below(i,fit)) :
    {Bool.pick(W.Flow,_,W.Jump{1n,ls,R.live(rows)},enter(~handler,limit,budget,4n,ls,rows,m)) == enter(~handler,limit,budget,4n,ls,rows,m) : W.Flow}
  {==}

def index(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,i: Nat,+base: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat) ->
  {run(~handler,limit,budget,6n,W.push(D.cursor(i),ls,W.Push{W.Frame{base},W.EmptyStack{}},R.live(rows)),m) ==
   run(~handler,limit,budget,9n,W.step_with(W.Add32{},W.Push{W.Scaled{i,8n},W.Push{W.Frame{base},W.EmptyStack{}}},
      ls,R.live(rows),m,0n),m) : W.Flow}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def address(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
           place: {W.get(ls,27n) == W.Frame{Nat.mul(k,8n)} : W.Slot},count: {W.get(ls,29n) == D.cursor(i) : W.Slot},
           size: {I.top(k,spare) == 3120n : Nat},fit: Z.Below(i,65n)) ->
  {enter(~handler,limit,budget,4n,ls,D.span(k,cells,rest),m) == run(~handler,limit,budget,9n,I.computed(I.address(k,i),3120n,D.span(k,cells,rest),ls),m) : W.Flow}:
  +rows = D.span(k,cells,rest)
  +base = Nat.mul(k,8n)
  +args : W.Stack = W.Push{W.Scaled{i,8n},W.Push{W.Frame{base},W.EmptyStack{}}}
  +flow = W.step_with(W.Add32{},args,ls,R.live(rows),m,0n)
  +done = I.computed(I.address(k,i),3120n,rows,ls)
  %L.exec(~handler,limit,budget,D.tail(9n),flow,m,done,D.step_ok(k,spare,i,cells,rest,ls,m,size,fit)) :
    {enter(~handler,limit,budget,4n,ls,rows,m) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,27n),W.Frame{base},place) :
    {run(~handler,limit,budget,5n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == run(~handler,limit,budget,9n,flow,m) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,29n),D.cursor(i),count) :
    {run(~handler,limit,budget,6n,W.push(_,ls,W.Push{W.Frame{base},W.EmptyStack{}},R.live(rows)),m) == run(~handler,limit,budget,9n,flow,m) : W.Flow}
  index(~handler,limit,budget,i,base,ls,rows,m)

def advanced(at: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{0n},W.SetAt{30n,W.Frame{at},ls}}

# Resolving the address runs the encoded resolver with its own loops.
# Both handlers see the empty alias chain, so both calls are identities.
def resolved(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
             +limit: Nat,+budget: Nat,+at: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat) -> Type:
  +args : W.Stack = W.Push{W.Long{0n},W.Push{W.Frame{at},W.EmptyStack{}}}
  +flow = W.step_with(W.Store64{},args,advanced(at,ls),R.live(rows),m,0n)
  {run(~handler,limit,budget,11n,W.push(W.Long{0n},W.SetAt{30n,W.Frame{at},ls},W.EmptyStack{},R.live(rows)),m) ==
   run(~handler,limit,budget,17n,flow,m) : W.Flow}

def resolver(at: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) ->
  resolved(~W.round_start,10n,3120n,at,ls,rows,m): {==}

def apply(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
          zero: {W.get(ls,6n) == W.Long{0n} : W.Slot},size: {I.top(k,spare) == 3120n : Nat},
          +fit: {Nat.is_lt(i,65n) == True{} : Bool},
          link: resolved(~handler,limit,budget,I.address(k,i),ls,D.span(k,cells,rest),m)) ->
  {run(~handler,limit,budget,9n,I.computed(I.address(k,i),3120n,D.span(k,cells,rest),ls),m) ==
   enter(~handler,limit,budget,17n,advanced(I.address(k,i),ls),D.span(k,D.added(i,cells),rest),m) : W.Flow}:
  +rows = D.span(k,cells,rest)
  +at = I.address(k,i)
  +new = advanced(at,ls)
  +args : W.Stack = W.Push{W.Long{0n},W.Push{W.Frame{at},W.EmptyStack{}}}
  +flow = W.step_with(W.Store64{},args,new,R.live(rows),m,0n)
  +done = R.initialized(new,D.span(k,D.added(i,cells),rest))
  %L.exec(~handler,limit,budget,D.tail(17n),flow,m,done,D.write_ok(k,spare,i,cells,rest,new,m,size,fit)) :
    {run(~handler,limit,budget,9n,I.computed(at,3120n,rows,ls),m) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Long{0n},zero) :
    {run(~handler,limit,budget,11n,W.push(_,W.SetAt{30n,W.Frame{at},ls},W.EmptyStack{},R.live(rows)),m) == run(~handler,limit,budget,17n,flow,m) : W.Flow}
  link

def again(i: Nat,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Jump{0n,W.SetAt{29n,W.Offset{1n+i},ls},R.live(rows)}

def next(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat) ->
  {run(~handler,limit,budget,18n,W.push(D.cursor(i),ls,W.EmptyStack{},R.live(rows)),m) ==
   Bool.pick(W.Flow,Nat.is_le(Nat.mul(1n+i,8n),3120n),again(i,ls,rows),W.Trap{}) : W.Flow}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def close(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
          count: {W.get(ls,29n) == D.cursor(i) : W.Slot},fit: Z.Below(i,65n)) ->
  {enter(~handler,limit,budget,17n,ls,rows,m) == again(i,ls,rows) : W.Flow}:
  +done = again(i,ls,rows)
  %Equal.sym(W.Slot,W.get(ls,29n),D.cursor(i),count) :
    {run(~handler,limit,budget,18n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
  %D.increment(i,fit) :
    {run(~handler,limit,budget,18n,W.push(D.cursor(i),ls,W.EmptyStack{},R.live(rows)),m) == Bool.pick(W.Flow,_,done,W.Trap{}) : W.Flow}
  next(~handler,limit,budget,i,ls,rows,m)

def turn(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
         +count: {W.get(ls,29n) == D.cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot},
         place: {W.get(ls,27n) == W.Frame{Nat.mul(k,8n)} : W.Slot},zero: {W.get(ls,6n) == W.Long{0n} : W.Slot},
         +size: {I.top(k,spare) == 3120n : Nat},+fit: {Nat.is_lt(i,65n) == True{} : Bool},
          link: resolved(~handler,limit,budget,I.address(k,i),ls,D.span(k,cells,rest),m)) ->
  {enter(~handler,limit,budget,0n,ls,D.span(k,cells,rest),m) ==
   W.Jump{0n,R.stored(1n+i,I.address(k,i),ls),R.live(D.span(k,D.added(i,cells),rest))} : W.Flow}:
  +rows = D.span(k,cells,rest)
  +after = D.span(k,D.added(i,cells),rest)
  +at = I.address(k,i)
  +done = again(i,advanced(at,ls),after)
  %Equal.sym(W.Flow,enter(~handler,limit,budget,0n,ls,rows,m),enter(~handler,limit,budget,4n,ls,rows,m),open_cell(~handler,limit,budget,i,ls,rows,m,count,bound,fit)) :
    {_ == done : W.Flow}
  %Equal.sym(W.Flow,enter(~handler,limit,budget,4n,ls,rows,m),run(~handler,limit,budget,9n,I.computed(at,3120n,rows,ls),m),
    address(~handler,limit,budget,k,spare,i,ls,cells,rest,m,place,count,size,U.valid(i,fit))) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,run(~handler,limit,budget,9n,I.computed(at,3120n,rows,ls),m),enter(~handler,limit,budget,17n,advanced(at,ls),after,m),
    apply(~handler,limit,budget,k,spare,i,ls,cells,rest,m,zero,size,fit,link)) : {_ == done : W.Flow}
  close(~handler,limit,budget,i,advanced(at,ls),after,m,count,U.valid(i,fit))
