import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

def live(rows: W.WordSpans) -> W.State:
  W.WordFrame{W.Saved{},3120n,rows}

def start() -> W.State:
  W.Copying{W.Saved{},3120n,W.Unknown{}}

def one(cells: W.WordWrites) -> W.WordSpans:
  W.WordSpan{1560n,520n,cells,W.NoSpans{}}

def pair(src: W.WordWrites,dst: W.WordWrites) -> W.WordSpans:
  W.WordSpan{2080n,520n,dst,one(src)}

def result(st: W.State) -> W.Flow:
  W.Run{W.BaseLocals{},W.EmptyStack{},st}

def value(v: W.Slot,st: W.State) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{v,W.EmptyStack{}},st}

def apply(op: W.Instr,args: W.Stack,st: W.State) -> W.Flow:
  F.path(W.step_with(op,args,W.BaseLocals{},st,0n,0n))

def plus(base: W.Slot,i: W.Slot,st: W.State) -> W.Flow:
  apply(W.Add32{},W.Push{i,W.Push{base,W.EmptyStack{}}},st)

def clear(base: Nat,n: Nat,st: W.State) -> W.Flow:
  apply(W.Fill{},W.Push{W.Large{n},W.Push{W.Flag{False{}},W.Push{W.Frame{base},W.EmptyStack{}}}},st)

def copy(src: Nat,dst: Nat,n: Nat,st: W.State) -> W.Flow:
  apply(W.Copy{},W.Push{W.Large{n},W.Push{W.Frame{src},W.Push{W.Frame{dst},W.EmptyStack{}}}},st)

def write(at: Nat,x: Nat,st: W.State) -> W.Flow:
  apply(W.Store64{},W.Push{W.Long{x},W.Push{W.Frame{at},W.EmptyStack{}}},st)

def read(at: Nat,st: W.State) -> W.Flow:
  apply(W.Load64{},W.Push{W.Frame{at},W.EmptyStack{}},st)

def added() -> {plus(W.Frame{0n},W.Large{520n},start()) == value(W.Frame{520n},start()) : W.Flow}: {==}
def prior() -> {plus(W.Frame{8n},W.Large{520n},start()) == W.Trap{} : W.Flow}: {==}
def plain() -> {plus(W.Frame{0n},W.Large{520n},W.Plain{W.Saved{}}) == W.Trap{} : W.Flow}: {==}
def scalar() -> {plus(W.Full32{0n},W.Large{520n},start()) == W.Trap{} : W.Flow}: {==}
def skew() -> {plus(W.Frame{0n},W.Large{521n},start()) == W.Trap{} : W.Flow}: {==}
def end() -> {plus(W.Frame{0n},W.Large{3120n},start()) == W.Trap{} : W.Flow}: {==}
def zero() -> {plus(W.Frame{0n},W.Large{0n},start()) == W.Trap{} : W.Flow}: {==}

def cleared() -> {clear(1560n,520n,start()) == result(live(one(W.AllZero{}))) : W.Flow}: {==}
def fills_end() ->
  {clear(2600n,520n,start()) == result(live(W.WordSpan{2600n,520n,W.AllZero{},W.NoSpans{}})) : W.Flow}: {==}
def overrun() -> {clear(2608n,520n,start()) == W.Trap{} : W.Flow}: {==}
def partial() -> {clear(1560n,519n,start()) == W.Trap{} : W.Flow}: {==}
def empty() -> {clear(1560n,0n,start()) == W.Trap{} : W.Flow}: {==}
def misaligned() -> {clear(1559n,520n,start()) == W.Trap{} : W.Flow}: {==}
def overlap() -> {clear(2072n,520n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def nonzero() ->
  {apply(W.Fill{},W.Push{W.Large{520n},W.Push{W.Flag{True{}},W.Push{W.Frame{1560n},W.EmptyStack{}}}},start()) ==
    W.Trap{} : W.Flow}: {==}
def record(ls: W.Slot) ->
  {clear(1560n,520n,W.Copying{W.Saved{},3120n,W.Cell{0n,ls,W.Unknown{}}}) == W.Trap{} : W.Flow}: {==}

def scaled_zero(n: Nat, st: W.State) -> W.Flow:
  apply(W.Mul32{},W.Push{W.Small{n},W.Push{W.Flag{False{}},W.EmptyStack{}}},st)

def zero_word() ->
  {scaled_zero(8n,live(one(W.AllZero{}))) == value(W.Scaled{0n,8n},live(one(W.AllZero{}))) : W.Flow}: {==}
def zero_stride() -> {scaled_zero(4n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def zero_outside() -> {scaled_zero(8n,start()) == W.Trap{} : W.Flow}: {==}

def indexed(i: Nat,stride: Nat) -> W.Flow:
  plus(W.Frame{1560n},W.Scaled{i,stride},live(pair(W.AllZero{},W.AllZero{})))

def first() -> {indexed(0n,8n) == value(W.Frame{1560n},live(pair(W.AllZero{},W.AllZero{}))) : W.Flow}: {==}
def last() -> {indexed(64n,8n) == value(W.Frame{2072n},live(pair(W.AllZero{},W.AllZero{}))) : W.Flow}: {==}
def adjacent() -> {indexed(65n,8n) == W.Trap{} : W.Flow}: {==}
def stride() -> {indexed(0n,4n) == W.Trap{} : W.Flow}: {==}
def middle() ->
  {plus(W.Frame{1568n},W.Scaled{0n,8n},live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def unfilled() -> {plus(W.Frame{1560n},W.Scaled{0n,8n},start()) == W.Trap{} : W.Flow}: {==}

def last_write(+x: Nat) ->
  {write(2072n,x,live(one(W.AllZero{}))) == result(live(one(W.WordAt{512n,x,W.AllZero{}}))) : W.Flow}: {==}
def last_read(+x: Nat) ->
  {read(2072n,live(one(W.WordAt{512n,x,W.AllZero{}}))) ==
   value(W.Long{x},live(one(W.WordAt{512n,x,W.AllZero{}}))) : W.Flow}: {==}
def first_unchanged(+x: Nat) ->
  {read(1560n,live(one(W.WordAt{512n,x,W.AllZero{}}))) ==
   value(W.Long{0n},live(one(W.WordAt{512n,x,W.AllZero{}}))) : W.Flow}: {==}
def newest(+x: Nat,+y: Nat) ->
  {read(1560n,live(one(W.WordAt{0n,y,W.WordAt{0n,x,W.AllZero{}}}))) ==
   value(W.Long{y},live(one(W.WordAt{0n,y,W.WordAt{0n,x,W.AllZero{}}}))) : W.Flow}: {==}
def missing() -> {read(2080n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def gap() -> {write(0n,8n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def split_load() -> {read(1561n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def split_store() -> {write(1561n,1n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def narrow() -> {apply(W.Load8{},W.Push{W.Frame{1560n},W.EmptyStack{}},live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def byte_store() ->
  {apply(W.StoreByte{},W.Push{W.Small{1n},W.Push{W.Frame{1560n},W.EmptyStack{}}},live(one(W.AllZero{}))) ==
    W.Trap{} : W.Flow}: {==}

def snapshot(+cells: W.WordWrites) ->
  {copy(1560n,2080n,520n,live(one(cells))) == result(live(pair(cells,cells))) : W.Flow}: {==}
def changed_source(+x: Nat,+y: Nat) ->
  {read(2592n,live(pair(W.WordAt{512n,y,W.AllZero{}},W.WordAt{512n,x,W.AllZero{}}))) ==
   value(W.Long{x},live(pair(W.WordAt{512n,y,W.AllZero{}},W.WordAt{512n,x,W.AllZero{}}))) : W.Flow}: {==}
def aliased() -> {copy(1560n,1560n,520n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def crosses() -> {copy(1560n,2072n,520n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def short() -> {copy(1560n,2080n,512n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def truncated() -> {copy(1560n,2608n,520n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def no_source() -> {copy(1560n,2080n,520n,start()) == W.Trap{} : W.Flow}: {==}
def bad_source() -> {copy(1568n,2080n,520n,live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def restored() ->
  {apply(W.WriteFrame{},W.Push{W.Frame{0n},W.EmptyStack{}},live(one(W.AllZero{}))) ==
   result(W.Plain{W.Saved{}}) : W.Flow}: {==}
def update_snapshot(+x: Nat,+y: Nat) ->
  {write(1560n,y,live(pair(W.WordAt{0n,x,W.AllZero{}},W.WordAt{0n,x,W.AllZero{}}))) ==
   result(live(pair(W.WordAt{0n,y,W.WordAt{0n,x,W.AllZero{}}},W.WordAt{0n,x,W.AllZero{}}))) : W.Flow}: {==}

# Use the interpreter's actual backedge. There is one final condition
# check in addition to the successful increments. A missing increment
# must exhaust the loop even when the frame has many more words.
def header(body: W.Code) -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.Ge32{},W.Step{W.BrIf{1n},body}}}}

def step() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.True32{},W.Step{W.Add32{},W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}}}}

def repeat(n: Nat,body: W.Code) -> W.Flow:
  +ls : W.Locals = W.SetAt{1n,W.Flag{False{}},W.SetAt{2n,W.Offset{n},W.BaseLocals{}}}
  +code : W.Code = W.Block{W.Loop{header(body),W.End{}},W.End{}}
  F.path(W.limited_in(code,W.Run{ls,W.EmptyStack{},live(one(W.AllZero{}))},0n,1n,0n))

def final_counter(f: W.Flow) -> W.Slot:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: W.get(ls,1n)
    case _: W.Unknown{}

def exact() -> {final_counter(repeat(2n,step())) == W.Offset{2n} : W.Slot}: {==}
def skipped() -> {final_counter(repeat(0n,step())) == W.Flag{False{}} : W.Slot}: {==}
def stalled() -> {repeat(2n,W.Step{W.Br{0n},W.End{}}) == W.Trap{} : W.Flow}: {==}
def excessive() -> {repeat(391n,step()) == W.Trap{} : W.Flow}: {==}
def next_past() ->
  {plus(W.Offset{390n},W.Flag{True{}},live(one(W.AllZero{}))) == W.Trap{} : W.Flow}: {==}
def inactive() -> {plus(W.Offset{0n},W.Flag{True{}},start()) == W.Trap{} : W.Flow}: {==}
