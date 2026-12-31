import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# A copy between records of different types. Both have four bytes, and so
# does the i32 at the start of the longer ones.
def flags(b: Bool) -> W.Slot:
  W.Entry{0n,0n,W.Flag{b},W.Entry{1n,1n,W.Flag{True{}},W.Entry{2n,2n,W.Flag{False{}},W.Entry{3n,3n,W.Flag{False{}},W.Unknown{}}}}}

def bytes() -> W.Slot:
  W.Entry{0n,0n,W.Small{7n},W.Entry{1n,1n,W.Small{1n},W.Entry{2n,2n,W.Small{0n},W.Entry{3n,3n,W.Small{0n},W.Unknown{}}}}}

def number(x: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Full32{x},W.Unknown{}}

def unset(width: W.Width) -> W.Slot:
  W.Entry{0n,0n,W.Column{0n,0n,width,W.Unknown{}},W.Unknown{}}

def unset_flags() -> W.Slot:
  W.Entry{0n,0n,W.Column{0n,0n,W.Boolean{},W.Unknown{}},W.Entry{1n,1n,W.Column{0n,0n,W.Boolean{},W.Unknown{}},
    W.Entry{2n,2n,W.Column{0n,0n,W.Boolean{},W.Unknown{}},W.Entry{3n,3n,W.Column{0n,0n,W.Boolean{},W.Unknown{}},W.Unknown{}}}}}

def record(cells: W.Slot) -> W.Slot:
  W.Record{0n,0n,cells}

def after(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Stores{W.Editing{W.Saved{},cells},W.Plain{W.Saved{}}}}: W.snapshot(cells)
    case W.Run{ls,W.EmptyStack{},W.Stores{W.Editing{W.Saved{},result},W.Copying{sp,top,cells}}}: W.snapshot(cells)
    case _: S.Fault{}

# Straight into the result.
def out(source: W.Slot, +layout: W.Slot, size: Nat) -> S.Value:
  after(W.draft_step(W.Copy{},W.Push{W.Small{size},W.Push{source,W.Push{W.Mutable{1n,0n,layout},W.EmptyStack{}}}},
    W.BaseLocals{},layout,W.Plain{W.Saved{}},0n,0n))

# Into the frame.
def local(source: W.Slot, +layout: W.Slot, size: Nat) -> S.Value:
  after(W.draft_step(W.Copy{},W.Push{W.Small{size},W.Push{source,W.Push{W.Frame{0n},W.EmptyStack{}}}},
    W.BaseLocals{},layout,W.Copying{W.Saved{},8n,layout},0n,0n))

def one(x: Nat) -> S.Value:
  S.put(0n,S.word(x),S.blank())

# A packed local can have a byte and an unsigned halfword between two
# full words. The second word starts at byte seven, inside a larger frame.
def columns() -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Byte{},W.Column{5n,2n,W.Unsigned16{},
    W.Column{7n,3n,W.Dword{},W.Unknown{}}}}}

def cells(kind: Nat) -> W.Slot:
  W.Cell{0n,W.Full32{13n},W.Cell{4n,W.Small{kind},W.Cell{5n,W.Half{65535n},
    W.Cell{7n,W.Full32{29n},W.Unknown{}}}}}

def copied(kind: Nat) -> W.State:
  W.Copying{W.Saved{},32n,W.Cell{12n,W.RowData{11n,cells(kind)},W.Unknown{}}}

def load(at: Nat, off: Nat) -> W.Flow:
  W.hold_advance(W.Load32{off},W.Push{W.Frame{at},W.EmptyStack{}},W.BaseLocals{},copied(2n),0n,0n)

def words() ->
  {[load(12n,0n),load(16n,3n)] ==
   [W.Run{W.BaseLocals{},W.Push{W.Full32{13n},W.EmptyStack{}},copied(2n)},
    W.Run{W.BaseLocals{},W.Push{W.Full32{29n},W.EmptyStack{}},copied(2n)}] : List<&2,W.Flow>}:
  {==}

# Before the base, inside a word, at either narrow field or at the end.
def no_word() ->
  {[load(11n,0n),load(12n,1n),load(12n,4n),load(12n,5n),load(23n,0n)] ==
   [W.Trap{},W.Trap{},W.Trap{},W.Trap{},W.Trap{}] : List<&2,W.Flow>}:
  {==}

def short_row() -> {W.held32(19n,12n,10n,cells(2n)) == W.Unknown{} : W.Slot}:
  {==}

def byte(at: Nat) -> W.Flow:
  W.hold_advance(W.StoreByte{},W.Push{W.Small{263n},W.Push{W.Frame{at},W.EmptyStack{}}},
    W.BaseLocals{},copied(2n),0n,0n)

def store_kind() ->
  {byte(16n) == W.Fork{True{},W.Run{W.BaseLocals{},W.EmptyStack{},copied(7n)},W.Trap{}} : W.Flow}:
  {==}

def allowed(f: W.Flow) -> Bool:
  match f:
    case W.Fork{ok,_,W.Trap{}}: ok
    case _: False{}

def no_overlap() ->
  {[allowed(byte(11n)),allowed(byte(12n)),allowed(byte(17n)),allowed(byte(18n)),allowed(byte(23n)),allowed(byte(24n))] ==
   [False{},False{},False{},False{},False{},False{}] : List<&2,Bool>}:
  {==}

def packed() ->
  {[W.packed_size(cells(7n),0n),S.count(S.materialize(W.given_cell(W.Halfword{},W.Half{65535n}))),
    S.count(S.materialize(W.given_cell(W.Byte{},W.Half{1n})))] == [11n,0n,0n] : List<&2,Nat>}:
  {==}

def pushed() ->
  {Bool.pick(List<&2,S.Cell>,W.given_fits(columns(),cells(7n),0n,0n,11n),W.given_row(columns(),cells(7n)),[]) ==
   [S.Scalar{13n},S.Scalar{7n},S.Scalar{65535n},S.Scalar{29n}] : List<&2,S.Cell>}:
  {==}

def same_type() -> {[out(record(number(7n)),unset(W.Dword{}),4n), local(record(number(7n)),unset(W.Dword{}),4n)]
                 == [one(7n),one(7n)] : List<&2,S.Value>}:
  {==}

# The other three bytes of the number come from the fields behind the first.
def narrow_fields() -> {[out(record(flags(True{})),unset(W.Dword{}),4n), local(record(flags(True{})),unset(W.Dword{}),4n),
                         out(record(bytes()),unset(W.Dword{}),4n), local(record(bytes()),unset(W.Dword{}),4n)]
                     == [S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

def wide_fields() -> {[out(record(number(1n)),unset_flags(),4n), local(record(number(1n)),unset_flags(),4n),
                       out(record(bytes()),unset_flags(),4n), local(record(number(1n)),unset(W.Word{}),8n)]
                   == [S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

# Too few or too many bytes, a source in the middle of a record, and a
# result or a frame that was never written.
def other_copies() -> {[out(record(number(7n)),unset(W.Dword{}),3n), out(record(number(7n)),unset(W.Dword{}),5n),
                        out(W.Record{0n,1n,number(7n)},unset(W.Dword{}),4n), out(record(unset(W.Dword{})),unset(W.Dword{}),4n)]
                    == [S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

# A writer can load the word it copied or a full set of replacement
# bytes. One overlapping byte invalidates the projected word.
def scratch(mem: W.Locals, top: Nat) -> W.State:
  W.Writing{W.Saved{},[],[],0n,0n,8n,W.Area{top,mem,W.Unknown{}}}

def read_scratch(mem: W.Locals, top: Nat) -> W.Flow:
  W.literal_step(W.Load64{},W.Push{W.Frame{0n},W.EmptyStack{}},W.BaseLocals{},scratch(mem,top),0n,8n)

def loaded(mem: W.Locals, x: Nat) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Long{x},W.EmptyStack{}},scratch(mem,16n)}

def saved() -> W.Locals:
  W.SetAt{0n,W.RowData{8n,W.Cell{0n,W.Long{7n},W.Unknown{}}},W.BaseLocals{}}

def written(mem: W.Locals) -> W.Locals:
  W.put_bytes([3n,0n,0n,0n,0n,0n,0n,0n],0n,mem)

def scratch_words() ->
  {[read_scratch(written(W.BaseLocals{}),16n),read_scratch(written(saved()),16n),
    read_scratch(W.SetAt{8n,W.Small{4n},saved()},16n)] ==
   [loaded(written(W.BaseLocals{}),3n),loaded(written(saved()),3n),
    loaded(W.SetAt{8n,W.Small{4n},saved()},7n)] : List<&2,W.Flow>}:
  {==}

def partial_words() ->
  {[read_scratch(W.SetAt{0n,W.Small{4n},saved()},16n),read_scratch(W.SetAt{7n,W.Small{4n},saved()},16n),
    read_scratch(written(W.BaseLocals{}),7n)] ==
   [W.Trap{},W.Trap{},W.Trap{}] : List<&2,W.Flow>}:
  {==}
