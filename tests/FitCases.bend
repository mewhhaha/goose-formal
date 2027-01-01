import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Code that gives an array of numbers another length. The record holds the
# array, a second array and a scalar. Local 1 is the new length and local 2
# the fill value. Each refused body changes one piece of the honest one.

def steps(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case x <> rest: W.Step{x,steps(rest,tail)}

def words(ptr: Nat, +xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{ptr,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

# Only an array with this mark has a pool that holds more rows.
def elastic(xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{3000n,8n,W.Elastic{W.Column{0n,0n,W.Word{},W.Unknown{}}},xs}

def record() -> W.Slot:
  W.Record{1000n,0n,
    W.Cell{0n,W.Inline{elastic([[5n],[6n],[7n]])},
    W.Cell{24n,W.Inline{words(5000n,[[8n]])},
    W.Cell{48n,W.Long{9n},W.Unknown{}}}}}

# The parts of the code: where the array is, the tests before it grows, the
# loop that fills it, the way to a shorter array, and the new length.
def room() -> List<&2,W.Instr>:
  [W.Get{7n},W.Get{6n},W.Load32{8n},W.Lt32{},W.Get{7n},W.Get{6n},W.Gt32{},W.Or32{},
   W.Get{8n},W.Get{6n},W.Get{7n},W.Sub32{},W.Extend32{},W.Gt64{},W.Or32{}]

def pages() -> List<&2,W.Instr>:
  [W.Get{7n},W.Get{8n},W.Wrap64{},W.Add32{},W.Tee{9n},W.Pages{},W.Small32{16n},W.Shl32{},W.Gt32{}]

def visit() -> List<&2,W.Instr>:
  [W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
   W.Get{2n},W.Store64{},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]

def growth() -> List<&2,W.Instr>:
  [W.Get{4n},W.Get{3n},W.Sub32{},W.Tee{5n},W.Extend32{},W.Const64{8n},W.Mul64{},W.Set{8n},
   W.Get{0n},W.Load32{8n},W.Tee{6n},W.Load32{0n},W.Set{7n}]

def cursor() -> List<&2,W.Instr>:
  [W.Get{6n},W.Get{9n},W.Store32{0n}]

def trap(tail: W.Code) -> W.Code:
  W.IfVoid{W.Step{W.Unreachable{},W.End{}},tail}

def grow(+measured: List<&2,W.Instr>, +space: List<&2,W.Instr>, +mapped: List<&2,W.Instr>,
         +start: W.Instr, +body: List<&2,W.Instr>, +moved: List<&2,W.Instr>) -> W.Code:
  loop : W.Code = W.Block{W.Loop{steps(body,W.End{}),W.End{}},steps(moved,W.End{})}
  steps(measured,steps(space,trap(steps(mapped,trap(W.Step{start,W.Step{W.Set{10n},loop}})))))

def shrink() -> List<&2,W.Instr>:
  [W.Get{3n},W.Get{4n},W.Sub32{},W.Extend32{},W.Const64{8n},W.Mul64{},W.Set{8n},
   W.Get{0n},W.Load32{8n},W.Load32{0n},W.Set{7n}]

def floor() -> List<&2,W.Instr>:
  [W.Get{7n},W.Extend32{},W.Get{0n},W.Load32{0n},W.Extend32{},W.Get{8n},W.Add64{},W.Lt64{}]

def back() -> List<&2,W.Instr>:
  [W.Get{0n},W.Load32{8n},W.Get{7n},W.Get{8n},W.Wrap64{},W.Sub32{},W.Store32{0n}]

def longer() -> W.Code:
  grow(growth(),room(),pages(),W.False32{},visit(),cursor())

def shorter() -> W.Code:
  steps(shrink(),steps(floor(),trap(steps(back(),W.End{}))))

def body(+yes: W.Code, +no: W.Code, +last: List<&2,W.Instr>) -> W.Code:
  steps([W.Get{0n},W.Load32{4n},W.Set{3n},W.Get{1n},W.Wrap64{},W.Tee{4n},W.Get{3n},W.Gt32{}],
    W.IfElse{yes,no,steps(last,W.End{})})

def size() -> List<&2,W.Instr>:
  [W.Get{0n},W.Get{4n},W.Store32{4n}]

# The array at an offset gets this length. The plan ends after the length is stored.
def run_in(+start: W.Slot, +code: W.Code, +at: Nat, +n: Nat, +count: Nat) -> S.Value:
  W.run_procedure(0n,code,W.SetAt{0n,start,W.SetAt{1n,W.Long{n},W.SetAt{2n,W.Long{4n},W.BaseLocals{}}}},0n,
    W.Switch{W.Fitting{at},W.Keep{count,W.Arrived{}}},[0n,1n,2n],0n,0n)

def run(+code: W.Code, +at: Nat, +n: Nat, +count: Nat) -> S.Value:
  run_in(record(),code,at,n,count)

def fitted(+code: W.Code, +n: Nat) -> S.Value:
  run(code,0n,n,12n)

def after(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Field{0n,S.Table{xs},S.Field{1n,S.Table{[[8n]]},S.Field{2n,S.Word{9n},S.EmptyRecord{}}}}}

def honest() -> W.Code:
  body(longer(),shorter(),size())

# The longer array, with one part of its code replaced.
def visited(+xs: List<&2,W.Instr>) -> S.Value:
  fitted(body(grow(growth(),room(),pages(),W.False32{},xs,cursor()),shorter(),size()),5n)

def grows() -> {fitted(honest(),5n) == after([[5n],[6n],[7n],[4n],[4n]]) : S.Value}:
  {==}

def stays() -> {fitted(honest(),3n) == after([[5n],[6n],[7n]]) : S.Value}:
  {==}

def shrinks() -> {fitted(honest(),1n) == after([[5n]]) : S.Value}:
  {==}

def ends() -> {fitted(honest(),0n) == after(Nil{}) : S.Value}:
  {==}

# The plan names the second array, or the scalar.
def other_array_refused() -> {run(honest(),24n,5n,12n) == S.Fault{} : S.Value}:
  {==}

def scalar_refused() -> {run(honest(),48n,5n,12n) == S.Fault{} : S.Value}:
  {==}

# The code changes the length of the second array instead.
def other_length_refused() ->
  {fitted(body(longer(),shorter(),[W.Get{0n},W.Get{4n},W.Store32{28n}]),5n) == S.Fault{} : S.Value}:
  {==}

# The cursor stays, or moves after the length is stored, or the length stays.
def old_cursor_refused() ->
  {fitted(body(grow(growth(),room(),pages(),W.False32{},visit(),Nil{}),shorter(),size()),5n) == S.Fault{} : S.Value}:
  {==}

def old_cursor_below_refused() ->
  {fitted(body(longer(),W.End{},size()),1n) == S.Fault{} : S.Value}:
  {==}

def wrong_order_refused() ->
  {run(steps(size(),honest()),0n,5n,15n) == S.Fault{} : S.Value}:
  {==}

def old_length_refused() -> {run(body(longer(),shorter(),Nil{}),0n,5n,9n) == S.Fault{} : S.Value}:
  {==}

def old_length_below_refused() -> {run(body(longer(),shorter(),Nil{}),0n,1n,9n) == S.Fault{} : S.Value}:
  {==}

# The number of rows before the change, instead of the one after it.
def first_length_refused() ->
  {fitted(body(longer(),shorter(),[W.Get{0n},W.Get{3n},W.Store32{4n}]),5n) == S.Fault{} : S.Value}:
  {==}

# No test of the arena, no test of the memory, or no fill.
def no_room_test_refused() ->
  {fitted(body(grow(growth(),[W.False32{}],pages(),W.False32{},visit(),cursor()),shorter(),size()),5n) == S.Fault{} : S.Value}:
  {==}

def no_page_test_refused() ->
  {fitted(body(grow(growth(),room(),[W.Get{7n},W.Get{8n},W.Wrap64{},W.Add32{},W.Set{9n},W.False32{}],W.False32{},visit(),cursor()),shorter(),size()),5n)
    == S.Fault{} : S.Value}:
  {==}

def no_floor_test_refused() ->
  {fitted(body(longer(),steps(shrink(),steps([W.Get{0n},W.Load32{8n},W.Get{8n},W.Wrap64{},W.Store32{0n}],W.End{})),size()),1n) == S.Fault{} : S.Value}:
  {==}

def no_fill_refused() -> {visited([W.Br{1n}]) == S.Fault{} : S.Value}:
  {==}

# The first new element stays as it was.
def late_start_refused() ->
  {fitted(body(grow(growth(),room(),pages(),W.True32{},visit(),cursor()),shorter(),size()),5n) == S.Fault{} : S.Value}:
  {==}

# A visit that skips an element, stores half of it, stores a changing number, or leaves early.
def two_steps_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{2n},W.Store64{},W.Get{10n},W.Small32{2n},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

def half_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Small32{4n},W.Store32{0n},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

def counter_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{10n},W.Extend32{},W.Store64{},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

def changing_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{2n},W.Store64{},W.Get{2n},W.Const64{1n},W.Add64{},W.Set{2n},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

def one_visit_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{2n},W.Store64{},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{1n}]) == S.Fault{} : S.Value}:
  {==}

# The loop changes its own bound.
def bound_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{2n},W.Store64{},W.Get{10n},W.Set{5n},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

# A field of the record is not stored while the loop runs, and the old rows are not read.
def scalar_store_refused() ->
  {visited([W.Get{10n},W.Get{5n},W.Ge32{},W.BrIf{1n},W.Get{0n},W.Small32{48n},W.Add32{},W.Get{2n},W.Store64{},
    W.Get{7n},W.Get{10n},W.Small32{3n},W.Shl32{},W.Add32{},
    W.Get{2n},W.Store64{},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}]) == S.Fault{} : S.Value}:
  {==}

def row_read_refused() ->
  {run(steps([W.Get{0n},W.Load32{0n},W.Load64{},W.Drop{}],honest()),0n,5n,16n) == S.Fault{} : S.Value}:
  {==}

# A length that does not fit in 32 bits.
def wide_length_refused() -> {fitted(body(longer(),shorter(),[W.Get{0n},W.Get{1n},W.Store64{}]),5n) == S.Fault{} : S.Value}:
  {==}

# The array gets one length and then another one. The result shows only the second
# length, so an array without the mark is refused also if it ends as it was.
def via(+k: Nat) -> W.Code:
  steps([W.Get{0n},W.Load32{4n},W.Set{3n},W.Get{1n},W.Wrap64{},W.Tee{4n},W.Get{3n},W.Gt32{}],
    W.IfElse{longer(),shorter(),steps(size(),
      steps([W.Get{0n},W.Load32{4n},W.Set{3n},W.Small32{k},W.Tee{4n},W.Get{3n},W.Gt32{}],
        W.IfElse{longer(),shorter(),steps(size(),W.End{})}))})

def unmarked(+layout: W.Slot, +k: Nat, +n: Nat) -> S.Value:
  run_in(W.Record{1000n,0n,W.Cell{0n,W.Inline{W.Rows{3000n,8n,layout,[[5n],[6n],[7n]]}},W.Unknown{}}},via(k),0n,n,23n)

def twice() -> {run(via(4n),0n,9n,23n) == after([[5n],[6n],[7n],[4n]]) : S.Value}:
  {==}

def there_and_back_refused() -> {unmarked(W.Column{0n,0n,W.Word{},W.Unknown{}},3n,9n) == S.Fault{} : S.Value}:
  {==}

def push_refused() -> {unmarked(W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}},4n,9n) == S.Fault{} : S.Value}:
  {==}

def clear_refused() -> {unmarked(W.Column{0n,0n,W.Word{},W.Unknown{}},0n,3n) == S.Fault{} : S.Value}:
  {==}

# Two i32 fields in one row. The loop copies that same frame image for
# each new row. The frame pointer is restored after the length is stored.
def columns(second: Nat) -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Column{second,1n,W.Dword{},W.Unknown{}}}

def draft(other: Nat) -> List<&2,W.Instr>:
  [W.Get{11n},W.Small32{3n},W.Store32{0n},W.Get{11n},W.Small32{5n},W.Store32{other}]

def destination(source: List<&2,W.Instr>) -> List<&2,W.Instr>:
  W.Get{10n} <> W.Get{5n} <> W.Ge32{} <> W.BrIf{1n} <>
  W.Get{7n} <> W.Get{10n} <> W.Small32{3n} <> W.Shl32{} <> W.Add32{} <> source

def copying(width: Nat) -> List<&2,W.Instr>:
  destination([W.Get{11n},W.Small32{width},W.Copy{},W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}])

def unfilled() -> List<&2,W.Instr>:
  [W.Get{11n},W.Small32{3n},W.Store32{0n},W.Get{11n},W.Tee{11n},W.Drop{}]

def offset_copy() -> List<&2,W.Instr>:
  destination([W.Get{11n},W.Small32{4n},W.Add32{},W.Small32{8n},W.Copy{},
               W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}])

def changed_draft() -> List<&2,W.Instr>:
  destination([W.Get{11n},W.Small32{6n},W.Store32{4n},W.Get{11n},W.Small32{8n},W.Copy{},
               W.Get{10n},W.True32{},W.Add32{},W.Set{10n},W.Br{0n}])

def copy_rows(+width: Nat, +layout: W.Slot, +init: List<&2,W.Instr>, +loop: List<&2,W.Instr>) -> S.Value:
  row : W.Slot = W.Record{1000n,0n,W.Cell{0n,W.Inline{W.Rows{3000n,8n,W.Elastic{layout},[[1n,2n]]}},W.Unknown{}}}
  start : W.Locals = W.SetAt{0n,row,W.SetAt{1n,W.Long{3n},W.SetAt{2n,W.Long{4n},W.BaseLocals{}}}}
  yes = grow(growth(),room(),pages(),W.False32{},loop,cursor())
  born = steps(init,body(yes,shorter(),[W.Get{0n},W.Get{4n},W.Store32{4n},W.Get{11n},W.WriteFrame{}]))
  code = steps([W.ReadFrame{},W.Tee{11n},W.Small32{width},W.Add32{},W.WriteFrame{}],born)
  plan : W.Plan = W.Switch{W.Buffer{},W.Keep{5n,W.Switch{W.Fitting{0n},W.Keep{18n,W.Switch{W.Buffer{},W.Keep{2n,W.Arrived{}}}}}}}
  W.run_procedure(0n,code,start,0n,plan,[0n],0n,48n)

def row_fill() ->
  {copy_rows(8n,columns(4n),draft(4n),copying(8n)) == S.Good{S.Field{0n,S.Table{[[1n,2n],[3n,5n],[3n,5n]]},S.EmptyRecord{}}} : S.Value}:
  {==}

def short_frame_refused() -> {copy_rows(4n,columns(4n),draft(4n),copying(8n)) == S.Fault{} : S.Value}:
  {==}

def double_store_refused() -> {copy_rows(8n,columns(4n),draft(0n),copying(8n)) == S.Fault{} : S.Value}:
  {==}

def overlapping_columns_refused() -> {copy_rows(8n,columns(2n),draft(2n),copying(8n)) == S.Fault{} : S.Value}:
  {==}

def short_copy_refused() -> {copy_rows(8n,columns(4n),draft(4n),copying(4n)) == S.Fault{} : S.Value}:
  {==}

def one_store_refused() -> {copy_rows(8n,columns(4n),draft(4n),visit()) == S.Fault{} : S.Value}:
  {==}

def incomplete_row_refused() -> {copy_rows(8n,columns(4n),unfilled(),copying(8n)) == S.Fault{} : S.Value}:
  {==}

def offset_copy_refused() -> {copy_rows(8n,columns(4n),draft(4n),offset_copy()) == S.Fault{} : S.Value}:
  {==}

def changing_draft_refused() -> {copy_rows(8n,columns(4n),draft(4n),changed_draft()) == S.Fault{} : S.Value}:
  {==}

# A local rebuild makes one bulk copy before the clear. Only a byte
# count derived from the exact row stride can advance the free cursor.
def token(part: W.RebuildPart) -> W.Slot:
  W.Listed{W.Rebuild{part}}

# Before opening the local list, a reserve can compare the old length
# with the desired count and return the input unchanged.
def reservation_fields() -> W.Slot:
  data : W.Slot = W.Rows{30n,16n,W.Elastic{W.Column{0n,0n,W.Word{},W.Unknown{}}},[[9n],[10n]]}
  W.Cell{8n,W.Inline{data},W.Cell{32n,W.Long{7n},W.Unknown{}}}

def before_reserve(part: W.ListPart, at: Nat, frame: Nat) -> W.State:
  receiver : W.Slot = W.Record{0n,at,reservation_fields()}
  W.Stores{W.Editing{token(W.Opening{part}),receiver},W.Copying{W.Saved{},frame,W.Unknown{}}}

def compared(at: Nat, n: Nat) -> W.Flow:
  stack : W.Stack = W.Push{W.Long{n},W.Push{token(W.OriginalSize{}),W.EmptyStack{}}}
  W.held_ordinary(W.GtS64{},stack,W.BaseLocals{},before_reserve(W.ListBefore{},at,56n),0n,56n)

def reserve_spare() ->
  {compared(8n,1n) == W.Run{W.BaseLocals{},W.Push{W.Flag{True{}},W.EmptyStack{}},
    before_reserve(W.ListBefore{},8n,56n)} : W.Flow}:
  {==}

def reserve_equal() ->
  {compared(8n,2n) == W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},
    before_reserve(W.ListBefore{},8n,56n)} : W.Flow}:
  {==}

def reserve_scalar_refused() -> {compared(32n,0n) == W.Trap{} : W.Flow}:
  {==}

def skip_reserve(channel: W.Slot, part: W.ListPart, frame: Nat) -> W.Flow:
  W.held_ordinary(W.WriteChannels{},W.Push{channel,W.EmptyStack{}},W.BaseLocals{},
    before_reserve(part,8n,frame),0n,56n)

def skipped_state(part: W.RebuildPart) -> W.State:
  W.Stores{W.Editing{token(part),W.Unknown{}},W.Editing{W.Saved{},W.open_cells(reservation_fields())}}

def unchanged_reserve() ->
  {skip_reserve(W.Listed{W.ListChannels{}},W.ListBefore{},56n) ==
   W.Run{W.BaseLocals{},W.EmptyStack{},skipped_state(W.Released{})} : W.Flow}:
  {==}

def reserve_missing_restore_refused() ->
  {W.settle_part(W.Rebuilding{8n},skipped_state(W.Released{}),0n,0n) == W.Unsettled{} : W.Settled}:
  {==}

def reserve_live_channel_refused() -> {skip_reserve(token(W.LiveChannels{}),W.ListBefore{},56n) == W.Trap{} : W.Flow}:
  {==}

def reserve_short_frame_refused() ->
  {skip_reserve(W.Listed{W.ListChannels{}},W.ListBefore{},55n) == W.Trap{} : W.Flow}:
  {==}

def reserve_open_channel_refused() ->
  {skip_reserve(W.Listed{W.ListChannels{}},W.ListOpen{0n},56n) == W.Trap{} : W.Flow}:
  {==}

def taking(part: W.RebuildPart) -> W.State:
  W.Stores{W.Editing{token(part),W.Unknown{}},W.Copying{W.Saved{},56n,W.Unknown{}}}

def transfer(amount: W.Slot, offset: Nat) -> W.Flow:
  dst : W.Stack = W.Push{W.Listed{W.ListCursor{offset}},W.EmptyStack{}}
  args : W.Stack = W.Push{amount,W.Push{token(W.OriginalBase{}),dst}}
  W.held_ordinary(W.Copy{},args,W.BaseLocals{},taking(W.Opening{W.ListOpen{0n}}),0n,56n)

def bulk_copy() ->
  {transfer(token(W.CopyBytes32{}),0n) == W.Run{W.BaseLocals{},W.EmptyStack{},taking(W.Transferred{})} : W.Flow}:
  {==}

def element_count_refused() -> {transfer(token(W.OriginalSize32{}),0n) == W.Trap{} : W.Flow}:
  {==}

def stale_destination_refused() -> {transfer(token(W.CopyBytes32{}),1n) == W.Trap{} : W.Flow}:
  {==}

def check_room(amount: W.Slot) -> W.Flow:
  args : W.Stack = W.Push{W.Listed{W.ListSpace{0n}},W.Push{amount,W.EmptyStack{}}}
  W.held_ordinary(W.Gt64{},args,W.BaseLocals{},taking(W.Opening{W.ListOpen{0n}}),0n,56n)

def room_for_copy() ->
  {check_room(token(W.CopyBytes{})) == W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},
    taking(W.Opening{W.ListOpen{0n}})} : W.Flow}:
  {==}

def spare_word_refused() -> {check_room(W.Long{8n}) == W.Trap{} : W.Flow}:
  {==}

def publish_copy(part: W.RebuildPart) -> W.Flow:
  args : W.Stack = W.Push{token(W.CopySize32{}),W.Push{W.Frame{0n},W.EmptyStack{}}}
  W.held_ordinary(W.Store32{4n},args,W.BaseLocals{},taking(part),0n,56n)

def after_cursor() ->
  {publish_copy(W.Advanced{}) == W.Run{W.BaseLocals{},W.EmptyStack{},taking(W.PublishedCopy{})} : W.Flow}:
  {==}

def before_cursor_refused() -> {publish_copy(W.Transferred{}) == W.Trap{} : W.Flow}:
  {==}

def scan_state(part: W.RebuildPart) -> W.State:
  W.Stores{W.Editing{token(part),W.Unknown{}},W.Editing{W.Saved{},W.Unknown{}}}

def closing(channel: W.Slot) -> W.Flow:
  W.held_ordinary(W.WriteChannels{},W.Push{channel,W.EmptyStack{}},W.BaseLocals{},
    scan_state(W.Scanning{W.Unknown{}}),0n,56n)

def returned_channel() ->
  {closing(W.Listed{W.ListChannels{}}) == W.Run{W.BaseLocals{},W.EmptyStack{},scan_state(W.Released{})} : W.Flow}:
  {==}

def wrong_channel_refused() -> {closing(W.Frame{0n}) == W.Trap{} : W.Flow}:
  {==}

# An inner continue restores the current depth. It cannot close the array.
def still_open() ->
  {closing(token(W.LiveChannels{})) == W.Run{W.BaseLocals{},W.EmptyStack{},scan_state(W.Scanning{W.Unknown{}})} : W.Flow}:
  {==}

def after_close_refused() ->
  {W.held_ordinary(W.Load64{},W.Push{W.Frame{0n},W.EmptyStack{}},W.BaseLocals{},scan_state(W.Released{}),0n,56n) == W.Trap{} : W.Flow}:
  {==}

def missing_restore_refused() ->
  {W.settle_part(W.Rebuilding{0n},scan_state(W.Released{}),0n,0n) == W.Unsettled{} : W.Settled}:
  {==}

def old_frame_refused(+at: Nat) ->
  {W.rebuild_local(W.Frame{at},W.Unknown{},False{}) == W.Unknown{} : W.Slot}:
  {==}

def copied_set(value: W.Slot) -> W.Flow:
  W.held_ordinary(W.Load32{0n},W.Push{W.Frame{32n},W.EmptyStack{}},W.BaseLocals{},
    scan_state(W.Scanning{W.Cell{8n,value,W.Unknown{}}}),0n,56n)

def loaded_set(+v: Nat) ->
  {copied_set(W.Full32{v}) == W.Run{W.BaseLocals{},W.Push{W.Full32{v},W.EmptyStack{}},
    scan_state(W.Scanning{W.Cell{8n,W.Full32{v},W.Unknown{}}})} : W.Flow}:
  {==}

def wrong_column_width_refused() -> {copied_set(W.Long{0n}) == W.Trap{} : W.Flow}:
  {==}

def before_row_copy_refused() ->
  {W.held_ordinary(W.Load32{0n},W.Push{W.Frame{32n},W.EmptyStack{}},W.BaseLocals{},
    scan_state(W.Scanning{W.Unknown{}}),0n,56n) == W.Trap{} : W.Flow}:
  {==}

# A by-value return copies the entire row to an unset result. The
# source and destination must both point at the beginning of a record.
def return_fields() -> W.Slot:
  W.Entry{0n,0n,W.Column{0n,0n,W.Word{},W.Unknown{}},
    W.Entry{8n,1n,W.Column{0n,0n,W.Boolean{},W.Unknown{}},W.Unknown{}}}

def return_copy(from: Nat, to: Nat, n: Nat, stride: Nat, tail: W.Slot, fields: W.Slot) -> W.Flow:
  row : W.Slot = W.Record{99n,from,W.RowData{stride,W.Cell{0n,W.Long{7n},tail}}}
  W.transfer(row,W.Editing{W.Saved{},fields},n,W.Mutable{40n,to,return_fields()},W.BaseLocals{},W.EmptyStack{})

def return_row(from: Nat, to: Nat, n: Nat, stride: Nat) -> W.Flow:
  return_copy(from,to,n,stride,W.Cell{8n,W.Flag{True{}},W.Unknown{}},return_fields())

def copied_full_row() -> {return_row(0n,0n,9n,9n) ==
  W.Run{W.BaseLocals{},W.EmptyStack{},W.Editing{W.Saved{},
    W.Entry{0n,0n,W.Long{7n},W.Entry{8n,1n,W.Flag{True{}},W.Unknown{}}}}} : W.Flow}:
  {==}

def offset_source_refused() -> {return_row(1n,0n,9n,9n) == W.Trap{} : W.Flow}:
  {==}

def offset_destination_refused() -> {return_row(0n,1n,9n,9n) == W.Trap{} : W.Flow}:
  {==}

def short_result_refused() -> {return_row(0n,0n,8n,9n) == W.Trap{} : W.Flow}:
  {==}

def long_result_refused() -> {return_row(0n,0n,10n,9n) == W.Trap{} : W.Flow}:
  {==}

def wrong_result_stride_refused() -> {return_row(0n,0n,10n,10n) == W.Trap{} : W.Flow}:
  {==}

def missing_flag_refused() ->
  {return_copy(0n,0n,9n,9n,W.Unknown{},return_fields()) == W.Trap{} : W.Flow}:
  {==}

def byte_for_flag_refused() ->
  {return_copy(0n,0n,9n,9n,W.Cell{8n,W.Small{1n},W.Unknown{}},return_fields()) == W.Trap{} : W.Flow}:
  {==}

def stale_result_refused() ->
  {return_copy(0n,0n,8n,8n,W.Unknown{},
    W.Entry{0n,0n,W.Column{0n,0n,W.Word{},W.Unknown{}},
      W.Entry{8n,1n,W.Flag{False{}},W.Unknown{}}}) == W.Trap{} : W.Flow}:
  {==}

# A pair hash uses three i32 fields. Its two temporary rows share
# the same header and release protocol as the wider-key tables.
def pair_columns() -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Dword{},W.Unknown{}}}}

def pair_header(width: Nat) -> W.Slot:
  W.Inline{W.Rows{0n,width,W.Elastic{pair_columns()},[]}}

def pair_origin(width: Nat) -> W.Slot:
  W.Record{0n,8n,W.Cell{8n,pair_header(width),W.Unknown{}}}

def pair_pending(width: Nat) -> W.State:
  W.Stores{W.Editing{token(W.Opening{W.ListBefore{}}),pair_origin(width)},W.Copying{W.Saved{},48n,W.Unknown{}}}

def pair_frame() -> {W.correct_frame(12n,48n) == True{} : Bool}:
  {==}

def wrong_pair_frame() -> {W.correct_frame(12n,56n) == False{} : Bool}:
  {==}

def missing_pair_frame() -> {W.correct_frame(0n,0n) == False{} : Bool}:
  {==}

def unknown_pair_width() -> {W.correct_frame(8n,40n) == False{} : Bool}:
  {==}

def pair_bytes(width: Nat, amount: Nat) -> W.Flow:
  args : W.Stack = W.Push{W.Long{amount},W.Push{token(W.OriginalSize{}),W.EmptyStack{}}}
  W.held_ordinary(W.Mul64{},args,W.BaseLocals{},pair_pending(width),0n,48n)

def pair_length() ->
  {pair_bytes(12n,12n) == W.Run{W.BaseLocals{},W.Push{token(W.CopyBytes{}),W.EmptyStack{}},pair_pending(12n)} : W.Flow}:
  {==}

def wrong_pair_length() -> {pair_bytes(12n,16n) == W.Trap{} : W.Flow}:
  {==}

def no_stride() -> {pair_bytes(0n,0n) == W.Trap{} : W.Flow}:
  {==}

def pair_cursor(op: W.Instr, factor: Nat) -> W.Flow:
  args : W.Stack = W.Push{W.Small{factor},W.Push{token(W.OriginalSize32{}),W.EmptyStack{}}}
  W.held_ordinary(op,args,W.BaseLocals{},pair_pending(12n),0n,48n)

def pair_cursor_bytes() ->
  {pair_cursor(W.Mul32{},12n) == W.Run{W.BaseLocals{},W.Push{token(W.CopyBytes32{}),W.EmptyStack{}},pair_pending(12n)} : W.Flow}:
  {==}

def shifted_pair_cursor_refused() -> {pair_cursor(W.Shl32{},4n) == W.Trap{} : W.Flow}:
  {==}

def short_pair_cursor_refused() -> {pair_cursor(W.Mul32{},8n) == W.Trap{} : W.Flow}:
  {==}

def pair_draft(at: Nat) -> W.Flow:
  args : W.Stack = W.Push{W.Small{at},W.Push{token(W.OuterFrame{0n}),W.EmptyStack{}}}
  W.rebuild_fit(W.Add32{},args,W.BaseLocals{},pair_pending(12n),0n,12n)

def separate_pair_draft() ->
  {pair_draft(36n) == W.Run{W.BaseLocals{},W.Push{W.Frame{0n},W.EmptyStack{}},pair_pending(12n)} : W.Flow}:
  {==}

def overlapping_pair_draft_refused() -> {pair_draft(32n) == W.Trap{} : W.Flow}:
  {==}

def pair_data() -> W.Slot:
  W.Cell{0n,W.Full32{3n},W.Cell{4n,W.Full32{5n},W.Cell{8n,W.Full32{9n},W.Unknown{}}}}

def scanning_pair(held: W.Slot) -> W.State:
  origin : W.Slot = W.Rows{0n,12n,W.Unknown{},[[3n,5n,9n]]}
  W.Stores{W.Editing{token(W.Scanning{held}),origin},W.Editing{W.Saved{},W.Unknown{}}}

def local_pair(width: Nat, amount: Nat) -> W.Flow:
  dst : W.Stack = W.Push{W.Frame{24n},W.EmptyStack{}}
  args : W.Stack = W.Push{W.Small{amount},W.Push{W.Record{0n,0n,W.RowData{width,pair_data()}},dst}}
  W.held_ordinary(W.Copy{},args,W.BaseLocals{},scanning_pair(W.Unknown{}),0n,48n)

def pair_row_copied() ->
  {local_pair(12n,12n) == W.Run{W.BaseLocals{},W.EmptyStack{},scanning_pair(pair_data())} : W.Flow}:
  {==}

def wrong_pair_row_width_refused() -> {local_pair(16n,16n) == W.Trap{} : W.Flow}:
  {==}

def partial_pair_row_refused() -> {local_pair(12n,8n) == W.Trap{} : W.Flow}:
  {==}

# Copy the saved row back into the second slot of the new table. The
# snapshot and both neighbouring rows must survive the publication.
def pair_target(xs: List<&2,List<&2,Nat>>) -> W.State:
  origin : W.Slot = W.Rows{0n,12n,W.Unknown{},[[3n,5n,9n]]}
  target : W.Slot = W.Inline{W.Rows{0n,12n,W.SliceAt{8n,pair_columns()},xs}}
  W.Stores{W.Editing{token(W.Scanning{pair_data()}),origin},
           W.Editing{W.Saved{},W.Entry{8n,0n,target,W.Unknown{}}}}

def store_pair(width: Nat, amount: Nat, key: Nat) -> W.Flow:
  dst : W.Slot = W.Existing{1n,W.RowData{width,W.SliceAt{key,pair_columns()}},0n}
  args : W.Stack = W.Push{W.Small{amount},W.Push{W.Frame{24n},W.Push{dst,W.EmptyStack{}}}}
  W.held_ordinary(W.Copy{},args,W.BaseLocals{},pair_target([[1n,2n,3n],[0n,0n,0n],[6n,7n,8n]]),0n,48n)

def pair_row_published() ->
  {store_pair(12n,12n,8n) ==
   W.Run{W.BaseLocals{},W.EmptyStack{},pair_target([[1n,2n,3n],[3n,5n,9n],[6n,7n,8n]])} : W.Flow}:
  {==}

def wrong_pair_destination() -> {store_pair(16n,16n,8n) == W.Trap{} : W.Flow}:
  {==}

def partial_pair_destination() -> {store_pair(12n,8n,8n) == W.Trap{} : W.Flow}:
  {==}

def wrong_pair_table() -> {store_pair(12n,12n,0n) == W.Trap{} : W.Flow}:
  {==}

def pair_key_load(op: W.Instr, offset: Nat) -> W.Flow:
  W.held_ordinary(op,W.Push{W.Frame{offset},W.EmptyStack{}},W.BaseLocals{},scanning_pair(pair_data()),0n,48n)

def first_pair_key() ->
  {pair_key_load(W.Load32{0n},24n) == W.Run{W.BaseLocals{},W.Push{W.Full32{3n},W.EmptyStack{}},scanning_pair(pair_data())} : W.Flow}:
  {==}

def second_pair_key() ->
  {pair_key_load(W.Load32{0n},28n) == W.Run{W.BaseLocals{},W.Push{W.Full32{5n},W.EmptyStack{}},scanning_pair(pair_data())} : W.Flow}:
  {==}

def wide_key_refused() -> {pair_key_load(W.Load64{},24n) == W.Trap{} : W.Flow}:
  {==}

# The fill loop multiplies its row index by the byte stride for 12-byte
# rows. A correct copy size does not excuse a different destination stride.
def pair_visit(stride: Nat) -> W.FillStep:
  body = steps([W.Get{21n},W.Get{17n},W.Ge32{},W.BrIf{1n},
                W.Get{19n},W.Get{21n},W.Small32{stride},W.Mul32{},W.Add32{},
                W.Set{22n},W.Get{22n},W.Get{14n},W.Small32{12n},W.Copy{},
                W.Get{21n},W.True32{},W.Add32{},W.Set{21n},W.Br{0n}],W.End{})
  ls : W.Locals = W.SetAt{17n,W.Enlarge{W.FillBound{}},W.SetAt{19n,W.Enlarge{W.FillBase{0n,12n}},W.SetAt{14n,W.Frame{0n},W.BaseLocals{}}}}
  cells : List<&2,S.Cell> = [S.Ones{32n},S.Ones{32n},S.Ones{32n}]
  W.visit_loop(1n,body,21n,ls,0n,12n,0n,W.Enlarge{W.Draft{12n,cells}})

def pair_stride() -> {pair_visit(12n) == W.FillRow{[S.Ones{32n},S.Ones{32n},S.Ones{32n}]} : W.FillStep}:
  {==}

def wrong_pair_stride_refused() -> {pair_visit(16n) == W.BadFill{} : W.FillStep}:
  {==}
