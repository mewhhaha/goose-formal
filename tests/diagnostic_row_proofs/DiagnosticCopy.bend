import Base
import ./SignedOrder.bend as O
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./DiagnosticRotate.bend as R

# The first store changes prev2. Keep that change visible to the second
# address calculation and load, even though neither accesses prev2.
def rows(g: D.Grid) -> W.WordSpans:
  match g:
    case D.Rows{a,b,c,x,y,z}: I.rows(a,b,c,x,y,z)

def mid(+j: Nat,g: D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,+b,c,x,y,z}:
      +off = Nat.mul(j,8n)
      D.Rows{W.WordAt{off,W.word_value(off,b),a},b,c,x,y,z}

def end(+j: Nat,g: D.Grid) -> D.Grid:
  match g:
    case D.Rows{a,+b,+c,x,y,z}:
      +off = Nat.mul(j,8n)
      D.Rows{W.WordAt{off,W.word_value(off,b),a},W.WordAt{off,W.word_value(off,c),b},c,x,y,z}

def from(start: Nat) -> W.Code:
  Q.select(Q.rotate(),start,58n)

def at(start: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.path(W.limited_in(from(start),f,m,10n,3120n))

def checked(j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{28n,W.Frame{0n},D.bases(W.SetAt{11n,W.Long{j},ls})}

def to_first(+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{28n,W.Frame{I.address(0n,j)},checked(j,ls)}

def value_a(j: Nat,g: D.Grid) -> Nat: W.word_value(Nat.mul(j,8n),D.prev(g))
def value_b(j: Nat,g: D.Grid) -> Nat: W.word_value(Nat.mul(j,8n),D.curr(g))

def prior(+j: Nat,g: D.Grid,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Long{value_a(j,g)},to_first(j,ls)}

def to_second(+j: Nat,g: D.Grid,ls: W.Locals) -> W.Locals:
  W.SetAt{28n,W.Frame{I.address(65n,j)},prior(j,g,ls)}

def current(+j: Nat,+g: D.Grid,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{value_b(j,g)},to_second(j,g,ls)}

def step(n: Nat,+j: Nat,+g: D.Grid,ls: W.Locals,m: Nat) -> W.Flow:
  match n:
    case 0n: F.path(D.run(Q.rotate(),D.bases(W.SetAt{11n,W.Long{j},ls}),g,m))
    case 1n: at(14n,I.computed(I.address(0n,j),3120n,rows(g),checked(j,ls)),m)
    case 2n: at(23n,I.computed(I.address(65n,j),3120n,rows(g),to_first(j,ls)),m)
    case 3n: at(26n,U.loaded(value_a(j,g),to_first(j,ls),rows(g)),m)
    case 4n: at(32n,U.stored(prior(j,g,ls),rows(mid(j,g))),m)
    case 5n: at(40n,I.computed(I.address(65n,j),3120n,rows(mid(j,g)),prior(j,g,ls)),m)
    case 6n: at(49n,I.computed(I.address(130n,j),3120n,rows(mid(j,g)),to_second(j,g,ls)),m)
    case 7n: at(52n,U.loaded(value_b(j,g),to_second(j,g,ls),rows(mid(j,g))),m)
    case _: U.stored(current(j,g,ls),rows(end(j,g)))

def address(+code: W.Code,+k: Nat,+j: Nat,+ls: W.Locals,+spans: W.WordSpans,+m: Nat,
            ok: {I.indexed(Nat.mul(k,8n),j,3120n,spans,ls,m) ==
                 I.computed(I.address(k,j),3120n,spans,ls) : W.Flow}) ->
  {F.path(W.limited_in(code,
    W.step_with(W.Add32{},W.Push{W.Scaled{j,8n},W.Push{W.Frame{Nat.mul(k,8n)},W.EmptyStack{}}},ls,U.live(spans),m,0n),
    m,10n,3120n)) ==
   F.path(W.limited_in(code,I.computed(I.address(k,j),3120n,spans,ls),m,10n,3120n)) : W.Flow}:
  +args : W.Stack = W.Push{W.Scaled{j,8n},W.Push{W.Frame{Nat.mul(k,8n)},W.EmptyStack{}}}
  F.exec_in(code,W.step_with(W.Add32{},args,ls,U.live(spans),m,0n),m,
    I.computed(I.address(k,j),3120n,spans,ls),3120n,ok)

def read(+code: W.Code,+addr: Nat,+x: Nat,+ls: W.Locals,+spans: W.WordSpans,+m: Nat,
         ok: {U.read(addr,ls,spans,m) == U.loaded(x,ls,spans) : W.Flow}) ->
  {F.path(W.limited_in(code,W.step_with(W.Load64{},W.Push{W.Frame{addr},W.EmptyStack{}},ls,U.live(spans),m,0n),
    m,10n,3120n)) == F.path(W.limited_in(code,U.loaded(x,ls,spans),m,10n,3120n)) : W.Flow}:
  +args : W.Stack = W.Push{W.Frame{addr},W.EmptyStack{}}
  F.exec_in(code,W.step_with(W.Load64{},args,ls,U.live(spans),m,0n),m,U.loaded(x,ls,spans),3120n,ok)

def write(+code: W.Code,+addr: Nat,+x: Nat,+ls: W.Locals,+spans: W.WordSpans,+after: W.WordSpans,+m: Nat,
          ok: {U.write(addr,x,ls,spans,m) == U.stored(ls,after) : W.Flow}) ->
  {F.path(W.limited_in(code,W.step_with(W.Store64{},W.Push{W.Long{x},W.Push{W.Frame{addr},W.EmptyStack{}}},
     ls,U.live(spans),m,0n),m,10n,3120n)) ==
   F.path(W.limited_in(code,U.stored(ls,after),m,10n,3120n)) : W.Flow}:
  +args : W.Stack = W.Push{W.Long{x},W.Push{W.Frame{addr},W.EmptyStack{}}}
  F.exec_in(code,W.step_with(W.Store64{},args,ls,U.live(spans),m,0n),m,U.stored(ls,after),3120n,ok)

def below(+j: Nat,fit: {Nat.is_lt(j,65n) == True{} : Bool}) -> {Nat.is_ge(j,65n) == False{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(j,65n),LT{},O.less(j,65n,U.valid(j,fit))) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def prev2_address(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(0n,j,g,ls,m) == step(1n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +args : W.Stack = W.Push{W.Scaled{j,8n},W.Push{W.Frame{0n},W.EmptyStack{}}}
      +checked_path = at(14n,W.step_with(W.Add32{},args,checked(j,ls),D.state(here),m,0n),m)
      %Equal.sym(Bool,Nat.is_ge(j,65n),False{},below(j,fit)) :
        {Bool.pick(W.Flow,_,W.Trap{},checked_path) == step(1n,j,here,ls,m) : W.Flow}
      address(from(14n),0n,j,checked(j,ls),I.rows(a,b,c,x,y,z),m,
        I.prev2(j,checked(j,ls),m,a,b,c,x,y,z,U.valid(j,fit)))

def prev_source(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(1n,j,g,ls,m) == step(2n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      address(from(23n),65n,j,to_first(j,ls),I.rows(a,b,c,x,y,z),m,
        I.prev(j,to_first(j,ls),m,a,b,c,x,y,z,U.valid(j,fit)))

def prev_value(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(2n,j,g,ls,m) == step(3n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      loaded = U.prev_read(j,0n,to_first(j,ls),m,a,b,c,x,y,z,fit)
      read(from(26n),I.address(65n,j),W.word_value(Nat.mul(j,8n),b),to_first(j,ls),I.rows(a,b,c,x,y,z),m,loaded)

def prev2_write(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(3n,j,g,ls,m) == step(4n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = prior(j,here,ls)
      +v = value_a(j,here)
      stored = U.prev2_write(j,v,new,m,a,b,c,x,y,z,fit)
      write(from(32n),I.address(0n,j),v,new,rows(here),rows(mid(j,here)),m,stored)

def prev_address(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(4n,j,g,ls,m) == step(5n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = prior(j,here,ls)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),value_a(j,here),a}
      address(from(40n),65n,j,new,rows(mid(j,here)),m,I.prev(j,new,m,updated,b,c,x,y,z,U.valid(j,fit)))

def curr_source(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(5n,j,g,ls,m) == step(6n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = to_second(j,here,ls)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),value_a(j,here),a}
      address(from(49n),130n,j,new,rows(mid(j,here)),m,I.curr(j,new,m,updated,b,c,x,y,z,U.valid(j,fit)))

def curr_value(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(6n,j,g,ls,m) == step(7n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = to_second(j,here,ls)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),value_a(j,here),a}
      loaded = U.curr_read(j,0n,new,m,updated,b,c,x,y,z,fit)
      read(from(52n),I.address(130n,j),value_b(j,here),new,rows(mid(j,here)),m,loaded)

def prev_write(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(7n,j,g,ls,m) == step(8n,j,g,ls,m) : W.Flow}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +new = current(j,here,ls)
      +v = value_b(j,here)
      +updated : W.WordWrites = W.WordAt{Nat.mul(j,8n),value_a(j,here),a}
      stored = U.prev_write(j,v,new,m,updated,b,c,x,y,z,fit)
      write(W.End{},I.address(65n,j),v,new,rows(mid(j,here)),rows(end(j,here)),m,stored)

def complete(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {step(0n,j,g,ls,m) == step(8n,j,g,ls,m) : W.Flow}:
  +done = step(8n,j,g,ls,m)
  %Equal.sym(W.Flow,step(0n,j,g,ls,m),step(1n,j,g,ls,m),prev2_address(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(1n,j,g,ls,m),step(2n,j,g,ls,m),prev_source(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(2n,j,g,ls,m),step(3n,j,g,ls,m),prev_value(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(3n,j,g,ls,m),step(4n,j,g,ls,m),prev2_write(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(4n,j,g,ls,m),step(5n,j,g,ls,m),prev_address(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(5n,j,g,ls,m),step(6n,j,g,ls,m),curr_source(j,g,ls,m,fit)) : {_ == done : W.Flow}
  %Equal.sym(W.Flow,step(6n,j,g,ls,m),step(7n,j,g,ls,m),curr_value(j,g,ls,m,fit)) : {_ == done : W.Flow}
  prev_write(j,g,ls,m,fit)

def rotation(+j: Nat,+g: D.Grid,+ls: W.Locals,+m: Nat,+fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {R.rotate(j,g,ls,m) == Some{R.rotated(Nat.mul(j,8n),g)} : Maybe<&2,W.State>}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      %Equal.sym(W.Flow,step(0n,j,here,ls,m),step(8n,j,here,ls,m),complete(j,here,ls,m,fit)) :
        {R.finished(_) == Some{R.rotated(Nat.mul(j,8n),here)} : Maybe<&2,W.State>}
      {==}
