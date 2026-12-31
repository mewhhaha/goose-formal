import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripCopy.bend as C
import ./TripCaller.bend as P
import ./TripGrid.bend as L
import ./TripInitial.bend as N
import ./TripFlow.bend as B
import ./TripAccess.bend as M

# The optimized last read has no explicit index test. The complete
# 8-byte load at column i fits in n words exactly when i < n.
def zero(n:Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+t: {==}

def within(i:Nat,n:Nat) ->
  {Nat.is_le(Nat.add(Nat.mul(i,8n),8n),Nat.mul(n,8n)) == Nat.is_lt(i,n) : Bool}:
  match i n:
    case 0n 0n: {==}
    case 0n 1n+t: zero(Nat.mul(t,8n))
    case 1n+j 0n: {==}
    case 1n+j 1n+t: within(j,t)

def missing(+i:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
            width:{W.span_size(520n,rows) == 520n : Nat},bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {I.indexed(520n,i,3120n,rows,ls,m) == W.Trap{} : W.Flow}:
  +at = I.address(65n,i)
  +end = Nat.add(Nat.mul(i,8n),8n)
  +ok = W.room(at,8n,3120n)
  +done = I.computed(at,3120n,rows,ls)
  %Equal.sym(Nat,W.span_size(520n,rows),520n,width) :
    {F.path(W.Fork{Bool.and(Nat.is_le(end,_),ok),done,W.Trap{}}) == W.Trap{} : W.Flow}
  %Equal.sym(Bool,Nat.is_le(end,520n),False{},
    Equal.trans(Bool,Nat.is_le(end,520n),Nat.is_lt(i,65n),False{},within(i,65n),bad)) :
    {F.path(W.Fork{Bool.and(_,ok),done,W.Trap{}}) == W.Trap{} : W.Flow}
  {==}

def stack(i:Nat) -> W.Stack:
  W.Push{W.Scaled{i,8n},W.Push{W.Frame{520n},W.EmptyStack{}}}

def from(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) -> W.Flow:
  N.go(Q.select(Q.answer(),8n,5n),W.step_with(W.Add32{},stack(i),ls,D.state(g),m,0n),m)

def run(ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(L.run(Q.answer(),ls,g,m))

def begin(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
          prev:{W.get(ls,24n) == W.Frame{520n} : W.Slot},
          index:{W.get(ls,5n) == W.Long{i} : W.Slot}) ->
  {run(ls,g,m) == from(i,ls,g,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +st = D.state(here)
      +base : W.Stack = W.Push{W.Frame{520n},W.EmptyStack{}}
      +out = from(i,ls,here,m)
      %Equal.sym(W.Slot,W.get(ls,24n),W.Frame{520n},prev) :
        {N.go(Q.select(Q.answer(),1n,12n),W.push(_,ls,W.EmptyStack{},st),m) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,5n),W.Long{i},index) :
        {N.go(Q.select(Q.answer(),4n,9n),W.push(_,ls,base,st),m) == out : W.Flow}
      {==}

def bad(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,invalid:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {from(i,ls,g,m) == W.Trap{} : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +op = W.step_with(W.Add32{},stack(i),ls,D.state(here),m,0n)
      +tail = Q.select(Q.answer(),8n,5n)
      %Equal.sym(W.Flow,from(i,ls,here,m),N.go(tail,W.Trap{},m),
        B.exec(~W.round_start,10n,3120n,tail,op,m,W.Trap{},missing(i,ls,C.rows(here),m,{==},invalid))) :
        {_ == W.Trap{} : W.Flow}
      {==}

def publish(value:Nat,ls:W.Locals,g:D.Grid) -> W.Flow:
  W.Jump{0n,W.SetAt{3n,W.Long{value},ls},D.state(g)}

def loaded(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+fit:{Nat.is_lt(i,65n) == True{} : Bool}) ->
  {from(i,ls,g,m) == publish(C.value_a(i,g),ls,g) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +rows = C.rows(here)
      +tail = Q.select(Q.answer(),8n,5n)
      +consumer = Q.select(Q.answer(),11n,2n)
      +at = I.address(65n,i)
      +v = C.value_a(i,here)
      +ready = N.go(tail,I.computed(at,3120n,rows,ls),m)
      %Equal.sym(W.Flow,from(i,ls,here,m),ready,C.address(tail,65n,i,ls,rows,m,
        I.prev(i,ls,m,a,b,c,x,y,z,U.valid(i,fit)))) : {_ == publish(v,ls,here) : W.Flow}
      C.read(consumer,at,v,ls,rows,m,U.prev_read(i,0n,ls,m,a,b,c,x,y,z,fit))

def observed(code:W.Code,f:W.Flow,m:Nat) -> S.Value:
  W.observe(W.looped_within(code,f,m,3120n))

def restored(+v:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             sp:{W.get(ls,22n) == W.Saved{} : W.Slot},frame:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {P.returns(publish(v,ls,g),m) == S.word(v) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +st = D.state(D.Rows{a,b,c,x,y,z})
      +now : W.Locals = W.SetAt{3n,W.Long{v},ls}
      %Equal.sym(W.Slot,W.get(ls,22n),W.Saved{},sp) :
        {observed(Q.select(Q.restore(),1n,4n),W.push(_,now,W.EmptyStack{},st),m) == S.word(v) : S.Value}
      %Equal.sym(W.Slot,W.get(ls,21n),W.Frame{0n},frame) :
        {observed(Q.select(Q.restore(),3n,2n),W.push(_,now,W.EmptyStack{},W.write_sp(st,W.Saved{})),m) == S.word(v) : S.Value}
      {==}

def answer(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+fit:Bool,
           +ok:{Nat.is_lt(i,65n) == fit : Bool},sp:{W.get(ls,22n) == W.Saved{} : W.Slot},
           frame:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {P.returns(from(i,ls,g,m),m) == A.get(i,D.prev(g)) : S.Value}:
  match fit:
    case False{}:
      %Equal.sym(W.Flow,from(i,ls,g,m),W.Trap{},bad(i,ls,g,m,ok)) :
        {P.returns(_,m) == A.get(i,D.prev(g)) : S.Value}
      Equal.sym(S.Value,A.get(i,D.prev(g)),S.Fault{},M.absent(i,D.prev(g),ok))
    case True{}:
      +v = C.value_a(i,g)
      %Equal.sym(W.Flow,from(i,ls,g,m),publish(v,ls,g),loaded(i,ls,g,m,ok)) :
        {P.returns(_,m) == A.get(i,D.prev(g)) : S.Value}
      Equal.trans(S.Value,P.returns(publish(v,ls,g),m),S.word(v),A.get(i,D.prev(g)),
        restored(v,ls,g,m,sp,frame),Equal.sym(S.Value,A.get(i,D.prev(g)),S.word(v),A.read(i,D.prev(g),ok)))

def complete(+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             prev:{W.get(ls,24n) == W.Frame{520n} : W.Slot},index:{W.get(ls,5n) == W.Long{i} : W.Slot},
             sp:{W.get(ls,22n) == W.Saved{} : W.Slot},frame:{W.get(ls,21n) == W.Frame{0n} : W.Slot}) ->
  {P.returns(run(ls,g,m),m) == A.get(i,D.prev(g)) : S.Value}:
  %Equal.sym(W.Flow,run(ls,g,m),from(i,ls,g,m),begin(i,ls,g,m,prev,index)) :
    {P.returns(_,m) == A.get(i,D.prev(g)) : S.Value}
  answer(i,ls,g,m,Nat.is_lt(i,65n),{==},sp,frame)
