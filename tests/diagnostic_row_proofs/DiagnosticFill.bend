import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Sequence.bend as E
import ./Threshold.bend as H
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./RoundFlow.bend as P
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticRows.bend as R

# The same loop writes each of the three fresh temporary regions.
# No restriction on the earlier regions' contents is needed.
def span(k: Nat,cells: W.WordWrites,rest: W.WordSpans) -> W.WordSpans:
  W.WordSpan{Nat.mul(k,8n),520n,cells,rest}

def width(+k: Nat,+cells: W.WordWrites,+rest: W.WordSpans) ->
  {W.span_size(Nat.mul(k,8n),span(k,cells,rest)) == 520n : Nat}:
  +base = Nat.mul(k,8n)
  %Equal.sym(Bool,Nat.is_eq(base,base),True{},E.reflexive(base)) :
    {Bool.pick(Nat,_,520n,W.span_size(base,rest)) == 520n : Nat}
  {==}

def step_ok(+k: Nat,+spare: Nat,+i: Nat,+cells: W.WordWrites,+rest: W.WordSpans,+ls: W.Locals,+m: Nat,
            size: {I.top(k,spare) == 3120n : Nat},fit: Z.Below(i,65n)) ->
  {I.indexed(Nat.mul(k,8n),i,3120n,span(k,cells,rest),ls,m) ==
   I.computed(I.address(k,i),3120n,span(k,cells,rest),ls) : W.Flow}:
  %size : {I.indexed(Nat.mul(k,8n),i,_,span(k,cells,rest),ls,m) ==
           I.computed(I.address(k,i),_,span(k,cells,rest),ls) : W.Flow}
  I.access(k,spare,i,span(k,cells,rest),ls,m,width(k,cells,rest),fit)

def added(i: Nat,cells: W.WordWrites) -> W.WordWrites:
  W.WordAt{Nat.mul(i,8n),0n,cells}

def write_ok(+k: Nat,+spare: Nat,+i: Nat,+cells: W.WordWrites,+rest: W.WordSpans,+ls: W.Locals,+m: Nat,
             +size: {I.top(k,spare) == 3120n : Nat},+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {U.write(I.address(k,i),0n,ls,span(k,cells,rest),m) ==
   U.stored(ls,span(k,added(i,cells),rest)) : W.Flow}:
  +at = I.address(k,i)
  +rows = span(k,cells,rest)
  +after = span(k,added(i,cells),rest)
  +old = W.word_value(Nat.mul(i,8n),cells)
  +hit = U.selected(k,i,0n,cells,rest,U.valid(i,fit))
  U.store(at,0n,ls,m,rows,old,after,U.saw(at,0n,rows,old,after,hit),U.set(at,0n,rows,old,after,hit),
    %size : {W.room(at,8n,_) == True{} : Bool}
    I.room(k,i,spare,U.valid(i,fit)))

def below(+i: Nat,+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {Nat.is_ge(B.low(32n,i),65n) == False{} : Bool}:
  %Equal.sym(Nat,B.low(32n,i),i,B.recover(32n,i,H.grow(i,65n,Z.weight(32n),U.valid(i,fit),Unit{}))) :
    {Nat.is_ge(_,65n) == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(i,65n),LT{},O.less(i,65n,U.valid(i,fit))) :
    {Cmp.is_ge(_) == False{} : Bool}
  {==}

def increment(+i: Nat,fit: Z.Below(i,65n)) -> {Nat.is_le(Nat.mul(1n+i,8n),3120n) == True{} : Bool}:
  %Equal.sym(Nat,Nat.mul(1n+i,8n),Nat.add(Nat.mul(i,8n),8n),A.swap(8n,Nat.mul(i,8n))) :
    {Nat.is_le(_,3120n) == True{} : Bool}
  H.le(Nat.add(Nat.mul(i,8n),8n),3120n,A.room(Nat.add(Nat.mul(i,8n),8n),521n,2600n,I.scale(i,65n,fit)))

def cursor(i: Nat) -> W.Slot:
  match i:
    case 0n: W.Flag{False{}}
    case 1n+j: W.Offset{1n+j}

def tail(start: Nat) -> W.Code:
  Q.select(Q.initialize(),start,22n)

def run(start: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(P.inner(tail(start),f,m))

def enter(n: Nat,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  run(n,R.initialized(ls,rows),m)

def header(+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
           count: {W.get(ls,29n) == cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot}) ->
  {enter(0n,ls,rows,m) ==
   Bool.pick(W.Flow,Nat.is_ge(B.low(32n,i),65n),W.Jump{1n,ls,R.live(rows)},enter(4n,ls,rows,m)) : W.Flow}:
  match i:
    case 0n:
      %Equal.sym(W.Slot,W.get(ls,29n),cursor(0n),count) :
        {run(1n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == enter(4n,ls,rows,m) : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,28n),W.Offset{65n},bound) :
        {run(2n,W.push(_,ls,W.Push{cursor(0n),W.EmptyStack{}},R.live(rows)),m) == enter(4n,ls,rows,m) : W.Flow}
      {==}
    case 1n+j:
      +j = j
      +done = Bool.pick(W.Flow,Nat.is_ge(B.low(32n,1n+j),65n),W.Jump{1n,ls,R.live(rows)},enter(4n,ls,rows,m))
      %Equal.sym(W.Slot,W.get(ls,29n),cursor(1n+j),count) :
        {run(1n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,28n),W.Offset{65n},bound) :
        {run(2n,W.push(_,ls,W.Push{cursor(1n+j),W.EmptyStack{}},R.live(rows)),m) == done : W.Flow}
      {==}

def open_cell(+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
              count: {W.get(ls,29n) == cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot},
              +fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {enter(0n,ls,rows,m) == enter(4n,ls,rows,m) : W.Flow}:
  %Equal.sym(W.Flow,enter(0n,ls,rows,m),
    Bool.pick(W.Flow,Nat.is_ge(B.low(32n,i),65n),W.Jump{1n,ls,R.live(rows)},enter(4n,ls,rows,m)),
    header(i,ls,rows,m,count,bound)) : {_ == enter(4n,ls,rows,m) : W.Flow}
  %Equal.sym(Bool,Nat.is_ge(B.low(32n,i),65n),False{},below(i,fit)) :
    {Bool.pick(W.Flow,_,W.Jump{1n,ls,R.live(rows)},enter(4n,ls,rows,m)) == enter(4n,ls,rows,m) : W.Flow}
  {==}

def index(i: Nat,+base: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat) ->
  {run(6n,W.push(cursor(i),ls,W.Push{W.Frame{base},W.EmptyStack{}},R.live(rows)),m) ==
   run(9n,W.step_with(W.Add32{},W.Push{W.Scaled{i,8n},W.Push{W.Frame{base},W.EmptyStack{}}},
      ls,R.live(rows),m,0n),m) : W.Flow}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def address(+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
           place: {W.get(ls,27n) == W.Frame{Nat.mul(k,8n)} : W.Slot},count: {W.get(ls,29n) == cursor(i) : W.Slot},
           size: {I.top(k,spare) == 3120n : Nat},fit: Z.Below(i,65n)) ->
  {enter(4n,ls,span(k,cells,rest),m) == run(9n,I.computed(I.address(k,i),3120n,span(k,cells,rest),ls),m) : W.Flow}:
  +rows = span(k,cells,rest)
  +base = Nat.mul(k,8n)
  +args : W.Stack = W.Push{W.Scaled{i,8n},W.Push{W.Frame{base},W.EmptyStack{}}}
  +flow = W.step_with(W.Add32{},args,ls,R.live(rows),m,0n)
  +done = I.computed(I.address(k,i),3120n,rows,ls)
  %P.exec(tail(9n),flow,m,done,step_ok(k,spare,i,cells,rest,ls,m,size,fit)) :
    {enter(4n,ls,rows,m) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,27n),W.Frame{base},place) :
    {run(5n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == run(9n,flow,m) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,29n),cursor(i),count) :
    {run(6n,W.push(_,ls,W.Push{W.Frame{base},W.EmptyStack{}},R.live(rows)),m) == run(9n,flow,m) : W.Flow}
  index(i,base,ls,rows,m)

def advanced(at: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{0n},W.SetAt{30n,W.Frame{at},ls}}

def apply(+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
          zero: {W.get(ls,6n) == W.Long{0n} : W.Slot},size: {I.top(k,spare) == 3120n : Nat},
          +fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {run(9n,I.computed(I.address(k,i),3120n,span(k,cells,rest),ls),m) ==
   enter(17n,advanced(I.address(k,i),ls),span(k,added(i,cells),rest),m) : W.Flow}:
  +rows = span(k,cells,rest)
  +at = I.address(k,i)
  +new = advanced(at,ls)
  +args : W.Stack = W.Push{W.Long{0n},W.Push{W.Frame{at},W.EmptyStack{}}}
  +flow = W.step_with(W.Store64{},args,new,R.live(rows),m,0n)
  +done = R.initialized(new,span(k,added(i,cells),rest))
  %P.exec(tail(17n),flow,m,done,write_ok(k,spare,i,cells,rest,new,m,size,fit)) :
    {run(9n,I.computed(at,3120n,rows,ls),m) == _ : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Long{0n},zero) :
    {run(11n,W.push(_,W.SetAt{30n,W.Frame{at},ls},W.EmptyStack{},R.live(rows)),m) == run(17n,flow,m) : W.Flow}
  {==}

def again(i: Nat,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Jump{0n,W.SetAt{29n,W.Offset{1n+i},ls},R.live(rows)}

def next(i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat) ->
  {run(18n,W.push(cursor(i),ls,W.EmptyStack{},R.live(rows)),m) ==
   Bool.pick(W.Flow,Nat.is_le(Nat.mul(1n+i,8n),3120n),again(i,ls,rows),W.Trap{}) : W.Flow}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def close(+i: Nat,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
          count: {W.get(ls,29n) == cursor(i) : W.Slot},fit: Z.Below(i,65n)) ->
  {enter(17n,ls,rows,m) == again(i,ls,rows) : W.Flow}:
  +done = again(i,ls,rows)
  %Equal.sym(W.Slot,W.get(ls,29n),cursor(i),count) :
    {run(18n,W.push(_,ls,W.EmptyStack{},R.live(rows)),m) == done : W.Flow}
  %increment(i,fit) :
    {run(18n,W.push(cursor(i),ls,W.EmptyStack{},R.live(rows)),m) == Bool.pick(W.Flow,_,done,W.Trap{}) : W.Flow}
  next(i,ls,rows,m)

def turn(+k: Nat,+spare: Nat,+i: Nat,+ls: W.Locals,+cells: W.WordWrites,+rest: W.WordSpans,+m: Nat,
         +count: {W.get(ls,29n) == cursor(i) : W.Slot},bound: {W.get(ls,28n) == W.Offset{65n} : W.Slot},
         place: {W.get(ls,27n) == W.Frame{Nat.mul(k,8n)} : W.Slot},zero: {W.get(ls,6n) == W.Long{0n} : W.Slot},
         +size: {I.top(k,spare) == 3120n : Nat},+fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {R.turn(ls,span(k,cells,rest),m) ==
   W.Jump{0n,R.stored(1n+i,I.address(k,i),ls),R.live(span(k,added(i,cells),rest))} : W.Flow}:
  +rows = span(k,cells,rest)
  +after = span(k,added(i,cells),rest)
  +at = I.address(k,i)
  +done = again(i,advanced(at,ls),after)
  %Equal.sym(W.Flow,enter(0n,ls,rows,m),enter(4n,ls,rows,m),open_cell(i,ls,rows,m,count,bound,fit)) :
    {_ == done : W.Flow}
  %Equal.sym(W.Flow,enter(4n,ls,rows,m),run(9n,I.computed(at,3120n,rows,ls),m),
    address(k,spare,i,ls,cells,rest,m,place,count,size,U.valid(i,fit))) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,run(9n,I.computed(at,3120n,rows,ls),m),enter(17n,advanced(at,ls),after,m),
    apply(k,spare,i,ls,cells,rest,m,zero,size,fit)) : {_ == done : W.Flow}
  close(i,advanced(at,ls),after,m,count,U.valid(i,fit))
