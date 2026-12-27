import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# A type row copied to the beginning of a writer's frame holds a count
# at byte 16. The output already contains data and must not change.
def state(top: Nat,mem: W.Locals) -> W.State:
  W.Writing{W.Saved{},[1n],[2n],1n,1n,194n,W.Area{top,mem,W.Unknown{}}}

def empty() -> W.Flow:
  W.Run{W.BaseLocals{},W.EmptyStack{},state(280n,W.BaseLocals{})}

def fields(x: Nat) -> W.Slot:
  W.Cell{16n,W.Long{x},W.Unknown{}}

def saved(x: Nat) -> W.Locals:
  W.SetAt{0n,W.RowData{180n,fields(x)},W.BaseLocals{}}

def copy(src: Nat,dst: Nat,n: Nat,cells: W.Slot,f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}:
      stack : W.Stack = W.Push{W.Small{n},W.Push{W.Record{0n,src,W.RowData{180n,cells}},
        W.Push{W.Frame{dst},W.EmptyStack{}}}}
      F.path(W.step_with(W.Copy{},stack,ls,st,0n,280n))
    case _: W.Trap{}

def read(at: Nat,f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}:
      F.path(W.step_with(W.Load64{},W.Push{W.Frame{at},W.EmptyStack{}},ls,st,0n,280n))
    case _: W.Trap{}

def write(at: Nat,f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}:
      stack : W.Stack = W.Push{W.Small{45n},W.Push{W.Frame{at},W.EmptyStack{}}}
      F.path(W.step_with(W.StoreByte{},stack,ls,st,0n,280n))
    case _: W.Trap{}

def row(x: Nat) -> W.Flow:
  copy(0n,0n,180n,fields(x),empty())

def loaded(x: Nat,mem: W.Locals) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Long{x},W.EmptyStack{}},state(280n,mem)}

def count(+x: Nat) -> {read(16n,row(x)) == loaded(x,saved(x)) : W.Flow}: {==}
def prior(+x: Nat) ->
  {read(16n,write(15n,row(x))) == loaded(x,W.SetAt{15n,W.Small{45n},saved(x)}) : W.Flow}: {==}
def later(+x: Nat) ->
  {read(16n,write(24n,row(x))) == loaded(x,W.SetAt{24n,W.Small{45n},saved(x)}) : W.Flow}: {==}

def overlap_first(x: Nat) -> {read(16n,write(16n,row(x))) == W.Trap{} : W.Flow}: {==}
def overlap_last(x: Nat) -> {read(16n,write(23n,row(x))) == W.Trap{} : W.Flow}: {==}
def overlap_middle(x: Nat) -> {read(16n,write(180n,write(19n,row(x)))) == W.Trap{} : W.Flow}: {==}
def absent(x: Nat) -> {read(8n,row(x)) == W.Trap{} : W.Flow}: {==}
def uninitialized() -> {read(16n,empty()) == W.Trap{} : W.Flow}: {==}
def overwritten(x: Nat) ->
  {read(16n,copy(0n,0n,180n,W.Unknown{},row(x))) == W.Trap{} : W.Flow}: {==}
def replaced(+x: Nat) ->
  {read(16n,copy(0n,0n,180n,fields(x),row(3n))) == loaded(x,saved(x)) : W.Flow}: {==}
def short() -> {copy(0n,0n,179n,fields(1n),empty()) == W.Trap{} : W.Flow}: {==}
def long() -> {copy(0n,0n,181n,fields(1n),empty()) == W.Trap{} : W.Flow}: {==}
def shifted() -> {copy(1n,0n,180n,fields(1n),empty()) == W.Trap{} : W.Flow}: {==}
def displaced() -> {copy(0n,8n,180n,fields(1n),empty()) == W.Trap{} : W.Flow}: {==}
def unknown_width() ->
  {read(16n,copy(0n,0n,180n,W.Cell{16n,W.Small{1n},W.Unknown{}},empty())) == W.Trap{} : W.Flow}: {==}
def off_row() ->
  {read(176n,copy(0n,0n,180n,W.Cell{176n,W.Long{1n},W.Unknown{}},empty())) == W.Trap{} : W.Flow}: {==}
def too_small() ->
  {copy(0n,0n,180n,fields(1n),W.Run{W.BaseLocals{},W.EmptyStack{},state(179n,W.BaseLocals{})}) == W.Trap{} : W.Flow}:
  {==}
def shrunk() ->
  {read(16n,W.Run{W.BaseLocals{},W.EmptyStack{},state(23n,saved(1n))}) == W.Trap{} : W.Flow}: {==}

def narrow() ->
  {F.path(W.step_with(W.Load8{},W.Push{W.Frame{16n},W.EmptyStack{}},W.BaseLocals{},
                      state(280n,saved(1n)),0n,280n)) == W.Trap{} : W.Flow}: {==}
def unaligned() ->
  {read(17n,copy(0n,0n,180n,W.Cell{17n,W.Long{1n},W.Unknown{}},empty())) == W.Trap{} : W.Flow}: {==}
def stale_byte() ->
  {copy(0n,0n,180n,fields(1n),write(16n,empty())) == row(1n) : W.Flow}: {==}
def not_a_byte() -> {W.fetch(1n,0n,saved(1n)) == W.Unknown{} : W.Slot}: {==}

# A multi-byte write can begin outside the saved field and still
# invalidate it. It must also fit in the frame, even past the snapshot.
def fill(at: Nat,n: Nat) -> W.Flow:
  stack : W.Stack = W.Push{W.Small{n},W.Push{W.Flag{False{}},W.Push{W.Frame{at},W.EmptyStack{}}}}
  F.path(W.step_with(W.Fill{},stack,W.BaseLocals{},state(280n,saved(7n)),0n,280n))

def across() -> {read(16n,fill(15n,2n)) == W.Trap{} : W.Flow}: {==}
def end_of_frame() -> {fill(279n,2n) == W.Trap{} : W.Flow}: {==}
def exact_end() ->
  {read(16n,fill(278n,2n)) == loaded(7n,W.put_bytes([0n,0n],278n,saved(7n))) : W.Flow}: {==}
