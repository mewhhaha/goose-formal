import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Tables.bend as T

# An earlier column either gets dropped or has a different offset.
def skip(+keep: Bool,+i: Nat,+at: Nat,+value: W.Slot,+rest: W.Slot,+answer: W.Slot,
         apart: {keep == True{} : Bool} -> {Nat.is_eq(i,at) == False{} : Bool},
         later: {W.field(rest,at) == answer : W.Slot}) ->
  {W.field(Bool.pick(W.Slot,keep,W.Cell{i,value,rest},rest),at) == answer : W.Slot}:
  match keep:
    case False{}: later
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(i,at),False{},apart({==})) :
        {Bool.pick(W.Slot,_,value,W.field(rest,at)) == answer : W.Slot}
      later

# Every projected i32 whose entire extent precedes the destination can
# be read again, irrespective of the contents of the new row.
def retained(earlier: T.Prefix,+at: Nat,+key: Nat,+tail: W.Slot,+row: List<&2,Nat>,
             +base: Nat,+fresh: W.Slot,apart: T.Apart(earlier,at),
             inside: {Nat.is_le(4n+at,base) == True{} : Bool}) ->
  {W.field(W.row_prefix(W.project(T.columns(earlier,at,key,W.Dword{},tail),row),base,fresh),at) ==
   W.Full32{S.cell(row,key)} : W.Slot}:
  match earlier:
    case T.Start{}:
      +v : W.Slot = W.Full32{S.cell(row,key)}
      +rest = W.row_prefix(W.project(tail,row),base,fresh)
      %Equal.sym(Bool,Nat.is_le(4n+at,base),True{},inside) :
        {W.field(Bool.pick(W.Slot,Bool.and(_,True{}),W.Cell{at,v,rest},rest),at) == v : W.Slot}
      %Equal.sym(Bool,Nat.is_eq(at,at),True{},T.equal(at)) :
        {Bool.pick(W.Slot,_,v,W.field(rest,at)) == v : W.Slot}
      {==}
    case T.Earlier{+i,k,w,+t}:
      (miss,more) = apart
      +v = W.column_value(w,S.cell(row,k))
      rest = W.row_prefix(W.project(T.columns(t,at,key,W.Dword{},tail),row),base,fresh)
      skip(Bool.and(Nat.is_le(4n+i,base),W.is_dword(v)),i,at,v,rest,W.Full32{S.cell(row,key)},
        yes => miss,retained(t,at,key,tail,row,base,fresh,more,inside))

def conflict(bad: {False{} == True{} : Bool}) -> Empty:
  %bad : Bool.pick(Type,_,Empty,Unit)
    Unit{}

def separate(i: Nat,base: Nat,+at: Nat,dword: Bool,
             kept: {Bool.and(Nat.is_le(4n+i,base),dword) == True{} : Bool}) ->
  {Nat.is_eq(i,Nat.add(base,at)) == False{} : Bool}:
  match i base:
    case 0n 0n: Empty.absurd({Nat.is_eq(0n,at) == False{} : Bool},conflict(kept))
    case 1n+n 0n: Empty.absurd({Nat.is_eq(1n+n,at) == False{} : Bool},conflict(kept))
    case 0n 1n+b: {==}
    case 1n+n 1n+b: separate(n,b,at,dword,kept)

# An arbitrary chain of cells in scratch, including values that the
# prefix filter cannot keep.
type ScratchCells is Data:
  NoCells{}
  OlderAt{offset: Nat, value: W.Slot, rest: ScratchCells}

def cells(image: ScratchCells) -> W.Slot:
  match image:
    case NoCells{}: W.Unknown{}
    case OlderAt{i,v,t}: W.Cell{i,v,cells(t)}

# No retained field can shadow a new field or fill in a missing one.
def unshadowed(old: ScratchCells,+base: Nat,+at: Nat,+fresh: W.Slot) ->
  {W.field(W.row_prefix(cells(old),base,fresh),Nat.add(base,at)) == W.field(fresh,Nat.add(base,at)) : W.Slot}:
  match old:
    case OlderAt{+i,+v,+t}:
      +pos = Nat.add(base,at)
      skip(Bool.and(Nat.is_le(4n+i,base),W.is_dword(v)),i,pos,v,W.row_prefix(cells(t),base,fresh),
        W.field(fresh,pos),yes => separate(i,base,at,W.is_dword(v),yes),unshadowed(t,base,at,fresh))
    case NoCells{}: {==}

# Frame instructions are checked separately from the projection laws.
# Only a successful transfer can supply the state for a subsequent load.
def frame(+size: Nat) -> W.Flow:
  W.resize(size,size,W.BaseLocals{},W.EmptyStack{},W.Plain{W.Saved{}})

def move(base: Nat,n: Nat,stride: Nat,data: W.Slot,before: W.Flow) -> W.Flow:
  match before:
    case W.Fork{True{},W.Run{ls,s,st},W.Trap{}}:
      W.step(W.Copy{},W.Push{W.Small{n},W.Push{W.Record{2000n,0n,W.RowData{stride,data}},
        W.Push{W.Frame{base},s}}},ls,st,0n)
    case _: W.Trap{}

def whole(base: Nat,+size: Nat,data: W.Slot,before: W.Flow) -> W.Flow:
  move(base,size,size,data,before)

def loaded(f: W.Flow) -> W.Slot:
  match f:
    case W.Run{_,W.Push{v,W.EmptyStack{}},_}: v
    case _: W.Unknown{}

def read(at: Nat,f: W.Flow) -> W.Flow:
  T.from_copy(W.Dword{},at,0n,f)

# The 176-byte frame in cc_queue_type. The first and left node indices
# are used after the symbol's flags and index have been read.
def queue(first: Nat,left: Nat,flags: Nat,index: Nat) -> W.Flow:
  node = W.project(W.Column{24n,4n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Unknown{}}},
    [0n,0n,0n,0n,first,0n,0n,left])
  symbol = W.project(W.Column{40n,5n,W.Word{},W.Column{72n,9n,W.Word{},W.Unknown{}}},
    [0n,0n,0n,0n,0n,flags,0n,0n,0n,index])
  whole(64n,112n,symbol,whole(0n,64n,node,frame(176n)))

def first_index(+x: Nat) -> {loaded(read(24n,queue(x,3n,64n,10n))) == W.Full32{x} : W.Slot}:
  {==}

def left_index(+x: Nat) -> {loaded(read(36n,queue(2n,x,64n,11n))) == W.Full32{x} : W.Slot}:
  {==}

def symbol_flags(+x: Nat) ->
  {loaded(T.from_copy(W.Word{},104n,0n,queue(2n,3n,x,10n))) == W.Long{x} : W.Slot}:
  {==}

def symbol_index(+x: Nat) ->
  {loaded(T.from_copy(W.Word{},136n,0n,queue(2n,3n,64n,x))) == W.Long{x} : W.Slot}:
  {==}

# Start with a longer row, then replace [64,72) without projecting
# anything from it. Neither the old row nor the new row has a sentinel
# field marking which bytes the second memory.copy wrote.
def one(at: Nat,value: W.Slot) -> W.Flow:
  whole(0n,96n,W.Cell{at,value,W.Unknown{}},frame(96n))

def blank(at: Nat,value: W.Slot) -> W.Flow:
  whole(64n,8n,W.Unknown{},one(at,value))

def adjacent(+x: Nat) -> {loaded(read(60n,blank(60n,W.Full32{x}))) == W.Full32{x} : W.Slot}:
  {==}

def one_byte_overlap() -> {read(61n,blank(61n,W.Full32{7n})) == W.Trap{} : W.Flow}:
  {==}

def fully_overwritten() -> {read(64n,blank(64n,W.Full32{7n})) == W.Trap{} : W.Flow}:
  {==}

def replacement() ->
  {loaded(read(64n,whole(64n,8n,W.Cell{0n,W.Full32{8n},W.Unknown{}},one(64n,W.Full32{7n})))) ==
   W.Full32{8n} : W.Slot}:
  {==}

def later_copy() ->
  {read(61n,whole(80n,8n,W.Unknown{},blank(61n,W.Full32{7n}))) == W.Trap{} : W.Flow}:
  {==}

def suffix_refused() -> {read(72n,blank(72n,W.Full32{7n})) == W.Trap{} : W.Flow}:
  {==}

def address_refused() -> {read(0n,blank(0n,W.Record{88n,0n,W.Unknown{}})) == W.Trap{} : W.Flow}:
  {==}

def wide_refused() -> {T.from_copy(W.Word{},0n,0n,blank(0n,W.Long{7n})) == W.Trap{} : W.Flow}:
  {==}

def partial_refused() ->
  {read(0n,move(64n,7n,8n,W.Unknown{},one(0n,W.Full32{7n}))) == W.Trap{} : W.Flow}:
  {==}

def unaligned_refused() ->
  {read(0n,whole(63n,8n,W.Unknown{},one(0n,W.Full32{7n}))) == W.Trap{} : W.Flow}:
  {==}

def beyond_frame_refused() ->
  {read(0n,whole(88n,9n,W.Unknown{},one(0n,W.Full32{7n}))) == W.Trap{} : W.Flow}:
  {==}

# Mixed stores stage rows in increasing address order and use the head
# cell as their last write. An earlier cell cannot become that head.
def staging() ->
  {W.mixed_step(W.Copy{},W.Push{W.Small{8n},W.Push{W.Record{2000n,0n,
    W.RowData{8n,W.Cell{0n,W.Long{3n},W.Unknown{}}}},W.Push{W.Frame{64n},W.EmptyStack{}}}},
    W.BaseLocals{},W.Editing{W.Saved{},W.Unknown{}},
    W.Copying{W.Saved{},72n,W.Cell{0n,W.Full32{7n},W.Unknown{}}},0n,72n) ==
   W.Fork{True{},W.Run{W.BaseLocals{},W.EmptyStack{},W.Stores{W.Editing{W.Saved{},W.Unknown{}},
    W.Copying{W.Saved{},72n,W.Cell{64n,W.Long{3n},W.Unknown{}}}}},W.Trap{}} : W.Flow}:
  {==}
