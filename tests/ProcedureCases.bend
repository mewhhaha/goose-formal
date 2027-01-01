import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# Compiled bodies that the procedure runner has to refuse, next to the
# honest form of each. Every body here is valid Wasm. A runner that
# accepts a refused one would return a value that memory does not hold.

def steps(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case x <> rest: W.Step{x,steps(rest,tail)}

def app(xs: List<&2,W.Instr>, ys: List<&2,W.Instr>) -> List<&2,W.Instr>:
  match xs:
    case Nil{}: ys
    case x <> rest: x <> app(rest,ys)

def alone(xs: List<&2,W.Instr>) -> W.Code:
  steps(xs,W.End{})

def receiver(fields: W.Slot) -> W.Locals:
  W.SetAt{0n,W.Record{1000n,0n,fields},W.BaseLocals{}}

def kept(n: Nat) -> W.Plan:
  W.Switch{W.Scalars{},W.Keep{n,W.Arrived{}}}

def numbers(header: Nat, data: Nat) -> W.Slot:
  W.Header{header,W.Rows{data,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[42n]]}}

def bytes() -> W.Slot:
  W.Header{2000n,W.Packed{3000n,0n,Nil{}}}

def number(n: Nat) -> W.Slot:
  W.Cell{0n,W.Long{n},W.Unknown{}}

# A pointer to a row is not a pointer to the record. The store must not
# read the row's column as a field after the part is closed.
def row_store() -> W.Code:
  alone([W.Get{0n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{0n},W.Wrap64{},W.Small32{3n},W.Shl32{},
    W.Add32{},W.Set{1n},W.Get{0n},W.Small32{12n},W.Add32{},W.Get{1n},W.Load64{},W.Store64{}])

def with_table(rest: W.Slot) -> W.Locals:
  receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),rest}})

def row_pointer(plan: W.Plan) -> S.Value:
  W.run_procedure(0n,row_store(),with_table(W.Cell{12n,W.Long{0n},W.Unknown{}}),0n,plan,[0n,1n,2n],8n,0n)

def row_pointer_refused() ->
  {row_pointer(W.Switch{W.Scalars{},W.Keep{12n,kept(6n)}}) == S.Fault{} : S.Value}:
  {==}

def row_pointer_honest() ->
  {row_pointer(kept(18n)) ==
    S.Good{S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.Field{2n,S.Word{42n},S.EmptyRecord{}}}}} : S.Value}:
  {==}

# The same pointer must not reach a callee as its record.
def store_nine() -> W.Code:
  alone([W.Get{0n},W.Const64{9n},W.Store64{}])

def lent_row(body: W.Code, kept_first: Nat) -> S.Value:
  W.run_procedure(1n,body,with_table(W.Unknown{}),0n,
    W.Switch{W.Scalars{},W.Keep{kept_first,W.LendWhole{[0n,8n],[0n,1n],[0n,0n],0n,kept(3n),W.Arrived{}}}},[0n,1n],8n,0n)

def lent_row_refused() ->
  {lent_row(steps([W.Get{0n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{0n},W.Wrap64{},W.Small32{3n},
    W.Shl32{},W.Add32{}],W.Call{W.Groups{0n,0n},1n,store_nine(),W.End{}}),11n) == S.Fault{} : S.Value}:
  {==}

def lent_record_honest() ->
  {W.run_procedure(1n,W.Step{W.Get{0n},W.Call{W.Groups{0n,0n},1n,store_nine(),W.End{}}},
    receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,bytes(),W.Unknown{}}}),0n,
    W.Switch{W.Buffer{},W.Keep{1n,W.LendWhole{[0n],[0n],[0n],0n,kept(3n),W.Arrived{}}}},[0n,1n],8n,0n) ==
    S.Good{S.Field{0n,S.Word{9n},S.Field{1n,S.Buffer{[],[]},S.EmptyRecord{}}}} : S.Value}:
  {==}

# A block in the callee ends with a number on its stack. A branch out of
# it, or its end, must not lose that number.
def leaves(inside: W.Code) -> W.Code:
  W.Step{W.Const64{9n},W.Block{inside,W.End{}}}

def lent_block(inside: W.Code, plan: W.Plan) -> S.Value:
  W.run_procedure(1n,
    W.Block{W.Step{W.Const64{5n},W.Step{W.Get{0n},W.Call{W.Groups{0n,0n},1n,leaves(inside),alone([W.Set{1n},W.Br{0n}])}}},
      alone([W.Get{0n},W.Get{1n},W.Store64{}])},
    receiver(number(7n)),0n,
    W.Within{W.Switch{W.Scalars{},W.Keep{2n,W.LendWhole{[0n],[0n],[0n],0n,plan,kept(2n)}}},kept(3n)},[0n],1n,0n)

def lent_block_refused() ->
  {lent_block(W.Block{alone([W.Br{1n}]),W.End{}},
    W.Switch{W.Scalars{},W.Keep{1n,W.Within{W.Keep{1n,W.Arrived{}},W.Arrived{}}}}) == S.Fault{} : S.Value}:
  {==}

# The 5 below an entered block is still there after its end.
def entered_honest() ->
  {W.run_procedure(0n,
    W.Step{W.Const64{5n},W.Block{alone([W.Get{0n},W.Const64{9n},W.Store64{}]),alone([W.Set{1n},W.Get{0n},W.Get{1n},W.Store64{}])}},
    receiver(number(7n)),0n,
    W.Switch{W.Scalars{},W.Keep{1n,W.Within{W.Keep{3n,W.Arrived{}},W.Keep{4n,W.Arrived{}}}}},[0n],1n,0n) ==
    S.Good{S.Field{0n,S.Word{5n},S.EmptyRecord{}}} : S.Value}:
  {==}

# The scratch buffer must not move while the part for a pop is open. The
# second frame starts at 16 here, whichever part reads the global.
def allocate() -> List<&2,W.Instr>:
  [W.ReadFrame{},W.Tee{2n},W.Small32{16n},W.Add32{},W.WriteFrame{}]

def pop() -> List<&2,W.Instr>:
  [W.Get{0n},W.Small32{16n},W.Add32{},W.Load32{0n},W.Tee{5n},W.Load32{8n},W.Get{5n},W.Load32{8n},W.Load32{0n},W.Const64{8n},
   W.Wrap64{},W.Sub32{},W.Store32{0n},W.Get{5n},W.Get{5n},W.Load32{4n},W.True32{},W.Sub32{},W.Store32{4n}]

def emit() -> List<&2,W.Instr>:
  [W.Get{3n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{2n},W.Small32{5n},W.StoreByte{},W.Get{3n},W.Small32{6n},W.StoreByte{},
   W.Get{0n},W.Load32{0n},W.Tee{4n},W.Load32{8n},W.Tee{6n},W.Load32{0n},W.Get{2n},W.Small32{1n},W.Copy{},W.Get{6n},W.Get{6n},
   W.Load32{0n},W.Const64{1n},W.Wrap64{},W.Add32{},W.Store32{0n},
   W.Get{4n},W.Get{4n},W.Load32{4n},W.True32{},W.Add32{},W.Store32{4n},W.Get{2n},W.WriteFrame{}]

def moved_frame(popped: Nat, last: Nat) -> S.Value:
  W.run_procedure(0n,steps(allocate(),steps(pop(),steps([W.ReadFrame{},W.Set{3n}],alone(emit())))),
    receiver(W.Cell{0n,bytes(),W.Cell{16n,numbers(4000n,5000n),W.Unknown{}}}),0n,
    W.Switch{W.Buffer{},W.Keep{5n,W.Switch{W.Dropping{16n},W.Keep{popped,W.Switch{W.Buffer{},W.Keep{last,W.Arrived{}}}}}}},
    [0n,1n],8n,48n)

def moved_frame_refused() ->
  {moved_frame(21n,34n) == S.Fault{} : S.Value}:
  {==}

def moved_frame_honest() ->
  {moved_frame(19n,36n) == S.Good{S.Field{0n,S.Buffer{[5n],[]},S.Field{1n,S.Table{[]},S.EmptyRecord{}}}} : S.Value}:
  {==}

# The caller holds 48 bytes of scratch space when it calls a writer that
# takes 48 more. The stated 96 bytes suffice and one less does not.
def frames(limit: Nat) -> S.Value:
  W.run_procedure(0n,
    steps([W.ReadFrame{},W.Tee{2n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.ReadFrame{},W.Tee{3n},W.Small32{32n},W.Add32{},
      W.WriteFrame{},W.Get{0n},W.Load32{0n}],
      W.Call{W.Groups{0n,0n},1n,alone([W.ReadFrame{},W.Tee{1n},W.Small32{48n},W.Add32{},W.WriteFrame{},W.Get{1n},W.WriteFrame{}]),
        alone([W.Get{2n},W.WriteFrame{}])}),
    receiver(W.Cell{0n,bytes(),W.Unknown{}}),0n,
    W.Switch{W.Buffer{},W.Keep{12n,W.LendBytes{0n,W.Switch{W.Buffer{},W.Keep{2n,W.Arrived{}}}}}},[0n],8n,limit)

def frames_refused() ->
  {frames(95n) == S.Fault{} : S.Value}:
  {==}

def frames_honest() ->
  {frames(96n) == S.Good{S.Field{0n,S.Buffer{[],[]},S.EmptyRecord{}}} : S.Value}:
  {==}

# A number may be stored in a new row while a scratch frame is open. The
# frame stays open after the store, so a body that keeps it has to fault.
def pushed(last: List<&2,W.Instr>, kept: Nat) -> S.Value:
  W.run_procedure(0n,
    steps([W.ReadFrame{},W.Tee{2n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{0n},W.Load32{0n},W.Tee{4n},W.Load32{8n},W.Tee{6n},
      W.Load32{0n},W.Const64{9n},W.Store64{},W.Get{6n},W.Get{6n},W.Load32{0n},W.Const64{8n},W.Wrap64{},W.Add32{},W.Store32{0n},
      W.Get{4n},W.Get{4n},W.Load32{4n},W.True32{},W.Add32{},W.Store32{4n}],alone(last)),
    receiver(W.Cell{0n,W.Header{2000n,W.Rows{3000n,8n,W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}},[[42n]]}},W.Unknown{}}),0n,
    W.Switch{W.Growing{0n},W.Keep{kept,W.Arrived{}}},[0n],8n,48n)

def pushed_refused() ->
  {pushed(Nil{},26n) == S.Fault{} : S.Value}:
  {==}

def pushed_honest() ->
  {pushed([W.Get{2n},W.WriteFrame{}],28n) == S.Good{S.Field{0n,S.Table{[[42n],[9n]]},S.EmptyRecord{}}} : S.Value}:
  {==}

# A record beside the written one is only read. Local 0 is written here,
# and local 1 has a number at 0 and a table at 8 that nothing may change.
def beside(fields: W.Slot) -> W.Locals:
  W.SetAt{1n,W.Record{7000n,0n,fields},receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,bytes(),W.Unknown{}}})}

def lent() -> W.Locals:
  beside(W.ReadOnly{W.Cell{0n,W.Long{5n},W.Cell{8n,numbers(8000n,9000n),W.Unknown{}}}})

def scalars(body: W.Code, n: Nat) -> S.Value:
  W.run_beside(0n,0n,body,lent(),0n,kept(n),[0n,1n],8n,0n)

def after(n: Nat) -> S.Value:
  S.Good{S.Field{0n,S.Word{n},S.Field{1n,S.Buffer{[],[]},S.EmptyRecord{}}}}

def beside_honest() ->
  {scalars(alone([W.Get{0n},W.Get{1n},W.Load64{},W.Store64{}]),4n) == after(5n) : S.Value}:
  {==}

def beside_store_refused() ->
  {scalars(alone([W.Get{1n},W.Get{0n},W.Load64{},W.Store64{}]),4n) == S.Fault{} : S.Value}:
  {==}

# The address of the first row of the table that is only read.
def lent_row_address() -> List<&2,W.Instr>:
  [W.Get{1n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{0n},W.Wrap64{},W.Small32{3n},W.Shl32{},W.Add32{}]

def beside_row_honest() ->
  {scalars(W.Step{W.Get{0n},steps(lent_row_address(),alone([W.Load64{},W.Store64{}]))},14n) == after(42n) : S.Value}:
  {==}

def beside_row_refused() ->
  {scalars(steps(lent_row_address(),alone([W.Const64{9n},W.Store64{}])),13n) == S.Fault{} : S.Value}:
  {==}

# Dropping a row stores a shorter length. The header is found the same way
# in both records.
def drop_row(at: Nat) -> W.Code:
  alone([W.Get{at},W.Small32{8n},W.Add32{},W.Load32{0n},W.Tee{5n},W.Load32{8n},W.Get{5n},W.Load32{8n},W.Load32{0n},W.Const64{8n},
    W.Wrap64{},W.Sub32{},W.Store32{0n},W.Get{5n},W.Get{5n},W.Load32{4n},W.True32{},W.Sub32{},W.Store32{4n}])

def dropped(at: Nat) -> S.Value:
  +fields : W.Slot = W.Cell{0n,W.Long{5n},W.Cell{8n,numbers(8000n,9000n),W.Unknown{}}}
  W.run_beside(0n,0n,drop_row(at),
    W.SetAt{1n,W.Record{7000n,0n,W.ReadOnly{fields}},receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),W.Unknown{}}})},0n,
    W.Switch{W.Dropping{8n},W.Keep{19n,W.Arrived{}}},[0n,1n],8n,0n)

def beside_drop_honest() ->
  {dropped(0n) == S.Good{S.Field{0n,S.Word{7n},S.Field{1n,S.Table{Nil{}},S.EmptyRecord{}}}} : S.Value}:
  {==}

def beside_drop_refused() -> {dropped(1n) == S.Fault{} : S.Value}:
  {==}

# A callee writes through its first parameter. Only the written record
# may stand there.
def beside_call(first: Nat, second: Nat, callee: W.Code, at: List<&2,Nat>, inner: Nat) -> S.Value:
  W.run_beside(0n,1n,W.Step{W.Get{first},W.Step{W.Get{second},W.Call{W.Groups{0n,0n},2n,callee,W.End{}}}},lent(),0n,
    W.Switch{W.Buffer{},W.Keep{2n,W.LendWhole{at,[0n],[0n],0n,kept(inner),W.Arrived{}}}},[0n,1n],8n,0n)

def copy() -> W.Code:
  alone([W.Get{0n},W.Get{1n},W.Load64{},W.Store64{}])

def beside_call_honest() ->
  {beside_call(0n,1n,copy(),[0n],4n) == after(5n) : S.Value}:
  {==}

def beside_call_refused() ->
  {beside_call(1n,0n,copy(),[0n],4n) == S.Fault{} : S.Value}:
  {==}

# A callee that gets the written record must not write the other one.
def beside_callee_refused() ->
  {beside_call(0n,1n,alone([W.Get{1n},W.Get{0n},W.Load64{},W.Store64{}]),[0n],4n) == S.Fault{} : S.Value}:
  {==}

# The same record is refused as the written one, and accepted without the mark.
def store_other() -> W.Code:
  alone([W.Get{1n},W.Const64{9n},W.Store64{}])

def beside_opened(fields: W.Slot) -> S.Value:
  W.run_beside(1n,0n,store_other(),beside(fields),0n,kept(3n),[0n,1n],8n,0n)

def beside_opened_honest() ->
  {beside_opened(W.Cell{0n,W.Long{5n},W.Cell{8n,bytes(),W.Unknown{}}}) == after(9n) : S.Value}:
  {==}

def beside_opened_refused() ->
  {beside_opened(W.ReadOnly{W.Cell{0n,W.Long{5n},W.Cell{8n,bytes(),W.Unknown{}}}}) == S.Fault{} : S.Value}:
  {==}

# The part for single fields and rows. Rows of both tables may change while
# it is open. The number of rows and every other part stay as they are.
def two_tables() -> W.Locals:
  receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),W.Cell{12n,numbers(4000n,5000n),W.Unknown{}}}})

def row_at(field: Nat, at: Nat) -> List<&2,W.Instr>:
  [W.Get{0n},W.Small32{field},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{at},W.Wrap64{},W.Small32{3n},W.Shl32{},W.Add32{}]

def cells(body: W.Code, plan: W.Plan) -> S.Value:
  W.run_procedure(0n,body,two_tables(),0n,plan,[0n,1n,2n],8n,0n)

def opened(n: Nat, rest: W.Plan) -> W.Plan:
  W.Switch{W.Cells{},W.Keep{n,rest}}

def tables(number: Nat, first: Nat, second: Nat) -> S.Value:
  S.Good{S.Field{0n,S.Word{number},S.Field{1n,S.Table{[[first]]},S.Field{2n,S.Table{[[second]]},S.EmptyRecord{}}}}}

# Keep the packed word of an inline table across a local, as in claim.
# Only its length can be returned without exposing the data address.
def held_table(back: List<&2,W.Instr>, n: Nat) -> S.Value:
  W.run_procedure(0n,alone(app([W.Get{0n},W.Small32{20n},W.Add32{},W.Load64{},W.Set{4n},W.Get{4n}],back)),
    receiver(W.Cell{20n,W.Inline{W.Rows{3000n,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[42n]]}},W.Unknown{}}),0n,
    opened(n,W.Arrived{}),[0n],0n,0n)

def return_inline_refused() -> {held_table(Nil{},6n) == S.Fault{} : S.Value}:
  {==}

def return_length_honest() ->
  {held_table([W.Count64{},W.Shr64{}],8n) == S.Good{S.Pair{S.Word{1n},S.Field{0n,S.Table{[[42n]]},S.EmptyRecord{}}}} : S.Value}:
  {==}

# For a separate header the address and the packed word are distinct.
def table_part(back: List<&2,W.Instr>, n: Nat) -> S.Value:
  W.run_procedure(0n,alone(app([W.Get{0n},W.Small32{8n},W.Add32{},W.Load32{0n}],back)),
    receiver(W.Cell{8n,numbers(2000n,3000n),W.Unknown{}}),0n,opened(n,W.Arrived{}),[0n],0n,0n)

def return_header_refused() -> {table_part(Nil{},4n) == S.Fault{} : S.Value}:
  {==}

def return_rows_refused() -> {table_part([W.Load64{}],5n) == S.Fault{} : S.Value}:
  {==}

def return_count_honest() ->
  {table_part([W.Load64{},W.Count64{},W.Shr64{}],7n) == S.Good{S.Pair{S.Word{1n},S.Field{0n,S.Table{[[42n]]},S.EmptyRecord{}}}} : S.Value}:
  {==}

def set_row(field: Nat, at: Nat) -> W.Code:
  steps(row_at(field,at),alone([W.Const64{9n},W.Store64{}]))

def cells_first_honest() -> {cells(set_row(8n,0n),opened(13n,W.Arrived{})) == tables(7n,9n,42n) : S.Value}:
  {==}

def cells_second_honest() -> {cells(set_row(12n,0n),opened(13n,W.Arrived{})) == tables(7n,42n,9n) : S.Value}:
  {==}

# Power64 is a full i64 constant, as in the flag on a deferred block.
# Store through the second table and preserve the first one.
def row_power(at: Nat, k: Nat) -> S.Value:
  cells(steps(row_at(12n,at),alone([W.Power64{k},W.Store64{}])),opened(13n,W.Arrived{}))

def cells_power_honest() -> {row_power(0n,7n) == tables(7n,42n,128n) : S.Value}:
  {==}

def cells_power_range_refused() -> {row_power(1n,7n) == S.Fault{} : S.Value}:
  {==}

# Even a malformed internal exponent must not write a 65th bit.
def cells_power_size_refused() -> {row_power(0n,64n) == S.Fault{} : S.Value}:
  {==}

# There is only one row, and nothing in this body compares the index.
def cells_range_refused() -> {cells(set_row(8n,1n),opened(13n,W.Arrived{})) == S.Fault{} : S.Value}:
  {==}

# A narrower store would leave the upper bytes of the number behind.
def cells_width_refused() ->
  {cells(steps(row_at(8n,0n),alone([W.Small32{9n},W.Store32{0n}])),opened(13n,W.Arrived{})) == S.Fault{} : S.Value}:
  {==}

# One field and two rows, with the first row read back after its store.
def cells_mixed_honest() ->
  {cells(steps(row_at(8n,0n),steps([W.Const64{9n},W.Store64{},W.Get{0n}],steps(row_at(8n,0n),alone([W.Load64{},W.Store64{}])))),
    opened(27n,W.Arrived{})) == tables(9n,9n,42n) : S.Value}:
  {==}

# The address of a row is forgotten when another part opens.
def cells_kept_address(first: Nat, second: Nat) -> S.Value:
  cells(steps(row_at(8n,0n),alone([W.Set{1n},W.Get{1n},W.Const64{9n},W.Store64{}])),opened(first,opened(second,W.Arrived{})))

def cells_address_honest() -> {cells_kept_address(0n,15n) == tables(7n,9n,42n) : S.Value}:
  {==}

def cells_address_refused() -> {cells_kept_address(12n,3n) == S.Fault{} : S.Value}:
  {==}

# A table must not lose a row in this part.
def cells_drop_refused() ->
  {W.run_procedure(0n,drop_row(0n),two_tables(),0n,opened(19n,W.Arrived{}),[0n,1n,2n],8n,0n) == S.Fault{} : S.Value}:
  {==}

# A callee may get the record itself, but not a place inside it.
def cells_lent(place: List<&2,W.Instr>, first: Nat) -> S.Value:
  W.run_procedure(1n,steps(place,W.Call{W.Groups{0n,0n},1n,store_nine(),W.End{}}),two_tables(),0n,
    opened(first,W.LendWhole{[0n],[0n],[0n],0n,kept(3n),W.Arrived{}}),[0n,1n,2n],8n,0n)

def cells_lent_honest() -> {cells_lent([W.Get{0n}],1n) == tables(9n,42n,42n) : S.Value}:
  {==}

def cells_lent_field_refused() -> {cells_lent([W.Get{0n},W.Small32{8n},W.Add32{}],3n) == S.Fault{} : S.Value}:
  {==}

def cells_lent_row_refused() -> {cells_lent(row_at(8n,0n),11n) == S.Fault{} : S.Value}:
  {==}

# A frame above the usual 48 bytes needs its prologue in one stretch, and
# the stated stack has to hold it.
def wide_frame(first: Nat, second: Nat, limit: Nat) -> S.Value:
  W.run_procedure(0n,alone([W.ReadFrame{},W.Tee{2n},W.Small32{64n},W.Add32{},W.WriteFrame{},W.Get{2n},W.WriteFrame{}]),
    receiver(W.Cell{0n,bytes(),W.Unknown{}}),0n,W.Switch{W.Buffer{},W.Keep{first,W.Keep{second,W.Arrived{}}}},[0n],8n,limit)

def wide_frame_honest() -> {wide_frame(5n,2n,64n) == S.Good{S.Field{0n,S.Buffer{[],[]},S.EmptyRecord{}}} : S.Value}:
  {==}

def wide_frame_limit_refused() -> {wide_frame(5n,2n,63n) == S.Fault{} : S.Value}:
  {==}

def wide_frame_hidden_refused() -> {wide_frame(4n,3n,64n) == S.Fault{} : S.Value}:
  {==}

# A view of the code buffer that was loaded before a byte is overwritten.
def one_byte(plan: W.Plan, code: W.Code) -> S.Value:
  W.run_procedure(0n,code,receiver(W.Cell{0n,W.Header{2000n,W.Packed{3000n,1n,[42n]}},W.Unknown{}}),4096n,plan,[0n],0n,0n)

def load_view(rest: W.Code) -> W.Code:
  steps([W.Get{0n},W.Load32{0n},W.Load64{},W.Set{1n}],rest)

def read_view() -> W.Code:
  alone([W.Get{1n},W.Wrap64{},W.Load8{},W.Extend32{}])

def overwrite(rest: W.Code) -> W.Code:
  steps([W.Get{0n},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{0n},W.From64{},W.To64{},W.Wrap64{},W.Add32{},W.Small32{9n},W.StoreByte{}],rest)

def overwritten(first: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{first},S.Field{0n,S.Buffer{[9n],Nil{}},S.EmptyRecord{}}}}

def old_view_refused() ->
  {one_byte(W.Switch{W.Scalars{},W.Keep{4n,W.Switch{W.Buffer{},W.Keep{15n,W.Arrived{}}}}},load_view(overwrite(read_view()))) == S.Fault{} : S.Value}:
  {==}

def old_view_cells_refused() ->
  {one_byte(W.Switch{W.Cells{},W.Keep{4n,W.Switch{W.Buffer{},W.Keep{15n,W.Arrived{}}}}},load_view(overwrite(read_view()))) == S.Fault{} : S.Value}:
  {==}

def new_view_honest() ->
  {one_byte(W.Switch{W.Buffer{},W.Keep{11n,W.Switch{W.Scalars{},W.Keep{8n,W.Arrived{}}}}},overwrite(load_view(read_view()))) == overwritten(9n) : S.Value}:
  {==}

# The same store inside a callee.
def overwriting() -> W.Code:
  alone([W.Get{0n},W.Load64{},W.Wrap64{},W.Get{1n},W.Wrap64{},W.Add32{},W.Small32{9n},W.StoreByte{}])

def lent_overwrite(rest: W.Code) -> W.Code:
  steps([W.Get{0n},W.Load32{0n},W.Const64{0n}],W.Call{W.Groups{0n,0n},2n,overwriting(),rest})

def old_view_beside_call_refused() ->
  {one_byte(W.Switch{W.Scalars{},W.Keep{4n,W.Switch{W.Buffer{},W.Keep{3n,W.LendBytes{0n,W.Switch{W.Buffer{},W.Keep{4n,W.Arrived{}}}}}}}},
    load_view(lent_overwrite(read_view()))) == S.Fault{} : S.Value}:
  {==}

def new_view_beside_call_honest() ->
  {one_byte(W.Switch{W.Buffer{},W.Keep{3n,W.LendBytes{0n,W.Switch{W.Scalars{},W.Keep{8n,W.Arrived{}}}}}},lent_overwrite(load_view(read_view())))
    == overwritten(9n) : S.Value}:
  {==}

# A slice argument is no view of the record and lasts.
def argument_honest() ->
  {W.run_procedure(0n,overwrite(read_view()),W.SetAt{1n,W.Packed{5000n,1n,[7n]},receiver(W.Cell{0n,W.Header{2000n,W.Packed{3000n,1n,[42n]}},W.Unknown{}})},
    4096n,W.Switch{W.Buffer{},W.Keep{11n,W.Switch{W.Scalars{},W.Keep{4n,W.Arrived{}}}}},[0n],0n,0n) == overwritten(7n) : S.Value}:
  {==}

# Two byte fields, of which the procedure writes one. An append through the
# header of the other one must not land in it.
def append_seven(at: Nat) -> W.Code:
  alone([W.Get{0n},W.Small32{at},W.Add32{},W.Load32{0n},W.Tee{4n},W.Load32{8n},W.Tee{6n},W.Load32{0n},W.Small32{7n},W.StoreByte{},
    W.Get{6n},W.Get{6n},W.Load32{0n},W.Const64{1n},W.Wrap64{},W.Add32{},W.Store32{0n},
    W.Get{4n},W.Get{4n},W.Load32{4n},W.True32{},W.Add32{},W.Store32{4n}])

def two_buffers(at: Nat) -> S.Value:
  W.run_procedure(0n,append_seven(at),receiver(W.Cell{4n,W.Header{2000n,W.DirectSlice{3000n,1n,[1n]}},
    W.Cell{8n,W.Header{2100n,W.Packed{4000n,1n,[2n]}},W.Unknown{}}}),4096n,W.Switch{W.Buffer{},W.Keep{23n,W.Arrived{}}},[0n,1n],1n,0n)

def other_buffer_refused() ->
  {two_buffers(4n) == S.Fault{} : S.Value}:
  {==}

def own_buffer_honest() ->
  {two_buffers(8n) == S.Good{S.Field{0n,S.View{0n,1n,[1n]},S.Field{1n,S.Buffer{[2n,7n],Nil{}},S.EmptyRecord{}}}} : S.Value}:
  {==}

# A local keeps the address of a header, never what it holds.
def held_length() -> W.Code:
  alone([W.Get{0n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Set{1n},W.Get{1n},W.Load64{},W.Count64{},W.Shr64{}])

def header_kept(plan: W.Plan) -> S.Value:
  W.run_procedure(0n,held_length(),with_table(W.Unknown{}),0n,plan,[0n,1n],8n,0n)

def header_not_bound_refused() ->
  {header_kept(W.Switch{W.Scalars{},W.Keep{5n,W.Switch{W.Cells{},W.Keep{4n,W.Arrived{}}}}}) == S.Fault{} : S.Value}:
  {==}

# The address in the local has to be that of the named field.
def other_header(at: Nat) -> S.Value:
  W.run_procedure(0n,held_length(),two_tables(),0n,W.Switch{W.Scalars{},W.Keep{5n,W.Rebind{W.Cells{},1n,at,W.Keep{4n,W.Arrived{}}}}},[0n,1n,2n],8n,0n)

def header_wrong_field_refused() ->
  {other_header(12n) == S.Fault{} : S.Value}:
  {==}

def header_right_field_honest() ->
  {other_header(8n) == S.Good{S.Pair{S.Word{1n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.Field{2n,S.Table{[[42n]]},S.EmptyRecord{}}}}}} : S.Value}:
  {==}

def header_bound_honest() ->
  {header_kept(W.Switch{W.Scalars{},W.Keep{5n,W.Rebind{W.Cells{},1n,8n,W.Keep{4n,W.Arrived{}}}}}) ==
    S.Good{S.Pair{S.Word{1n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}} : S.Value}:
  {==}

# A record behind a stored reference of the read-only record is not the
# written one, also after a change of the part.
def behind_reference(tail: List<&2,W.Instr>, plan: W.Plan) -> S.Value:
  W.run_beside(0n,0n,steps([W.Get{1n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Set{2n}],alone(tail)),
    W.SetAt{1n,W.Record{7000n,0n,W.ReadOnly{W.Cell{8n,W.Record{9000n,0n,W.Cell{0n,W.Long{5n},W.Unknown{}}},W.Unknown{}}}},
      receiver(W.Cell{0n,W.Long{7n},W.Unknown{}})},0n,plan,[0n],0n,0n)

def reopened(n: Nat) -> W.Plan:
  W.Switch{W.Scalars{},W.Keep{5n,W.Switch{W.Scalars{},W.Keep{n,W.Arrived{}}}}}

def behind_reference_honest() ->
  {behind_reference([W.Get{2n},W.Load64{}],reopened(2n)) == S.Good{S.Pair{S.Word{5n},S.Field{0n,S.Word{7n},S.EmptyRecord{}}}} : S.Value}:
  {==}

def behind_reference_store_refused() ->
  {behind_reference([W.Get{2n},W.Const64{9n},W.Store64{}],reopened(3n)) == S.Fault{} : S.Value}:
  {==}

# A test against a power of two compares without a sign, for any number.
def reaches(x: Nat) -> S.Value:
  W.run(alone([W.Get{0n},W.Power64{7n},W.Ge64{}]),W.SetAt{0n,W.Long{x},W.BaseLocals{}},100n)

def power_exact(+x: Nat) ->
  {reaches(x) == S.bit(Z.high(7n,x)) : S.Value}:
  {==}

def power_honest() ->
  {reaches(128n) == S.bit(True{}) : S.Value}:
  {==}

def power_refused() ->
  {reaches(127n) == S.bit(False{}) : S.Value}:
  {==}

# The source row and a compiled eight-byte fill agree on negative
# powers of two. Decode the same word for insertion and replacement.
def negative_fill(+k: Nat) ->
  {S.row_cell(S.Limit{True{},1n+k},S.PendingRow{Nil{}}) ==
   S.Good{S.PendingRow{W.fresh_cell(8n,W.Limit{True{},1n+k})}} : S.Value}:
  {==}

def decoded_fill(+k: Nat) ->
  {S.materialize(W.fresh_cell(8n,W.Limit{True{},1n+k})) ==
   [B.boundary(True{},1n+k)] : List<&2,Nat>}:
  {==}

def placed_fill(+k: Nat) ->
  {W.placed_row(W.fresh_cell(8n,W.Limit{True{},1n+k}),0n,[[]],0n) ==
   [[B.boundary(True{},1n+k)]] : List<&2,List<&2,Nat>>}:
  {==}

def narrow_fill_refused(+k: Nat) ->
  {[W.fresh_cell(4n,W.Limit{True{},1n+k}),W.fresh_cell(1n,W.Limit{True{},1n+k})] ==
   [[],[]] : List<&2,List<&2,S.Cell>>}:
  {==}

def fill_constants() ->
  {[W.fresh_cell(8n,W.Limit{True{},0n}),W.fresh_cell(8n,W.Limit{True{},1n})] ==
   [[S.Ones{64n}],[S.NegativePower{1n}]] : List<&2,List<&2,S.Cell>>}:
  {==}

# Loops of a procedure. This one counts the second local up from zero until
# it reaches three, and then stores it in the first field.
def stepping(body: List<&2,W.Instr>) -> W.Code:
  steps([W.Const64{0n},W.Set{1n}],
    W.Block{W.Loop{steps([W.Get{1n},W.Const64{3n},W.Eq64{},W.BrIf{1n}],alone(body)),W.End{}},
      alone([W.Get{0n},W.Get{1n},W.Store64{}])})

def next_round() -> List<&2,W.Instr>:
  [W.Get{1n},W.Const64{1n},W.Add64{},W.Set{1n},W.Br{0n}]

def looping(body: List<&2,W.Instr>, plan: W.Plan, width: Nat, rounds: Nat) -> S.Value:
  W.run_looped(0n,0n,stepping(body),receiver(number(7n)),0n,plan,[0n],0n,0n,width,W.Trip{rounds,W.NoTrips{},W.NoTrips{}},W.NoCallee{})

def looping_honest() ->
  {looping(next_round(),kept(6n),2n,4n) == S.Good{S.Field{0n,S.Word{3n},S.EmptyRecord{}}} : S.Value}:
  {==}

def too_few_rounds_refused() ->
  {looping(next_round(),kept(6n),2n,3n) == S.Fault{} : S.Value}:
  {==}

# A round sees nothing of the locals that the width leaves out.
def narrow_round_refused() ->
  {looping(next_round(),kept(6n),1n,4n) == S.Fault{} : S.Value}:
  {==}

# A loop without a limit gets no round.
def unlimited_loop_refused() ->
  {W.run_looped(0n,0n,stepping(next_round()),receiver(number(7n)),0n,kept(6n),[0n],0n,0n,2n,W.NoTrips{},W.NoCallee{}) == S.Fault{} : S.Value}:
  {==}

# A store in every round happens as often as in memory: 7 + 1 + 1 + 1, and
# the last store after the loop is of the counter.
def adding(plan: W.Plan) -> S.Value:
  W.run_looped(0n,0n,steps([W.Const64{0n},W.Set{1n}],
    W.Block{W.Loop{steps([W.Get{1n},W.Const64{3n},W.Eq64{},W.BrIf{1n},W.Get{0n},W.Get{0n},W.Load64{},W.Const64{1n},W.Add64{},W.Store64{}],alone(next_round())),W.End{}},
      W.End{}}),receiver(number(7n)),0n,plan,[0n],0n,0n,2n,W.Trip{4n,W.NoTrips{},W.NoTrips{}},W.NoCallee{})

def adding_honest() ->
  {adding(kept(4n)) == S.Good{S.Field{0n,S.Word{10n},S.EmptyRecord{}}} : S.Value}:
  {==}

# The stack that a loop's body needs counts against the limit.
def framed(limit: Nat) -> S.Value:
  W.run_looped(0n,0n,steps([W.Const64{0n},W.Set{1n}],
    W.Block{W.Loop{steps([W.Get{1n},W.Const64{3n},W.Eq64{},W.BrIf{1n},W.ReadFrame{},W.Tee{2n},W.Small32{32n},W.Add32{},W.WriteFrame{},
      W.Get{2n},W.WriteFrame{}],alone(next_round())),W.End{}},W.End{}}),
    receiver(W.Cell{0n,bytes(),W.Unknown{}}),0n,W.Switch{W.Buffer{},W.Keep{4n,W.Arrived{}}},[0n],8n,limit,3n,
    W.Trip{4n,W.NoTrips{},W.NoTrips{}},W.NoCallee{})

def deep_loop_refused() -> {framed(47n) == S.Fault{} : S.Value}:
  {==}

def deep_loop_honest() -> {framed(48n) == S.Good{S.Field{0n,S.Buffer{[],[]},S.EmptyRecord{}}} : S.Value}:
  {==}

# A part that only reads. It sees every field, and a store to the record
# in it is no run, also if nothing reads the field again.
def reading(body: List<&2,W.Instr>, count: Nat) -> S.Value:
  W.run_procedure(0n,alone(body),receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),
    W.Cell{12n,W.Header{4000n,W.Packed{5000n,1n,[42n]}},W.Unknown{}}}}),4096n,
    W.Switch{W.Reading{},W.Keep{count,W.Arrived{}}},[0n,1n,2n],8n,48n)

def unchanged(answer: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{answer},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.Field{2n,S.Buffer{[42n],Nil{}},S.EmptyRecord{}}}}}}

def reading_field_honest() -> {reading([W.Get{0n},W.Load64{}],2n) == unchanged(7n) : S.Value}:
  {==}

def reading_row_honest() -> {reading(app(row_at(8n,0n),[W.Load64{}]),12n) == unchanged(42n) : S.Value}:
  {==}

def reading_byte_honest() ->
  {reading([W.Get{0n},W.Small32{12n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Load8{},W.Extend32{}],8n) == unchanged(42n) : S.Value}:
  {==}

def reading_store_refused() -> {reading([W.Get{0n},W.Const64{9n},W.Store64{},W.Const64{1n}],4n) == S.Fault{} : S.Value}:
  {==}

def reading_same_store_refused() -> {reading([W.Get{0n},W.Const64{7n},W.Store64{},W.Const64{1n}],4n) == S.Fault{} : S.Value}:
  {==}

def reading_row_store_refused() -> {reading(app(row_at(8n,0n),[W.Const64{9n},W.Store64{},W.Const64{1n}]),14n) == S.Fault{} : S.Value}:
  {==}

def reading_byte_store_refused() ->
  {reading([W.Get{0n},W.Small32{12n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Small32{9n},W.StoreByte{},W.Const64{1n}],9n) == S.Fault{} : S.Value}:
  {==}

# A row that is copied to the frame is known in the same part only.
def framing() -> List<&2,W.Instr>:
  app([W.ReadFrame{},W.Tee{1n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{1n}],app(row_at(8n,0n),[W.Small32{8n},W.Copy{}]))

def framed_row(plan: W.Plan) -> S.Value:
  W.run_procedure(0n,alone(app(framing(),[W.Get{1n},W.Load64{},W.Get{1n},W.WriteFrame{}])),
    with_table(W.Unknown{}),0n,W.Switch{W.Reading{},plan},[0n,1n],8n,48n)

def framed_row_honest() ->
  {framed_row(W.Keep{23n,W.Arrived{}}) == S.Good{S.Pair{S.Word{42n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}} : S.Value}:
  {==}

def framed_row_reopened_refused() ->
  {framed_row(W.Keep{19n,W.Switch{W.Reading{},W.Keep{4n,W.Arrived{}}}}) == S.Fault{} : S.Value}:
  {==}

# A part that holds the copied row leaves it to the parts behind it. The frame
# is then closed for every store.
def held_row(body: List<&2,W.Instr>, behind: W.Plan) -> S.Value:
  W.run_procedure(0n,alone(app(framing(),body)),with_table(W.Unknown{}),0n,W.Switch{W.Holding{},W.Keep{19n,behind}},[0n,1n],8n,48n)

def close_held() -> List<&2,W.Instr>:
  [W.Get{1n},W.WriteFrame{}]

def then_read(count: Nat) -> W.Plan:
  W.Switch{W.Reading{},W.Keep{count,W.Arrived{}}}

def held_row_honest() ->
  {held_row(app([W.Get{1n},W.Load64{}],close_held()),then_read(4n))
    == S.Good{S.Pair{S.Word{42n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}} : S.Value}:
  {==}

def held_store(part: W.Section) -> S.Value:
  held_row(app([W.Get{1n},W.Const64{9n},W.Store64{},W.Get{1n},W.Load64{}],close_held()),
    W.Switch{part,W.Keep{3n,then_read(4n)}})

def held_store_scalars_refused() -> {held_store(W.Scalars{}) == S.Fault{} : S.Value}:
  {==}

def held_store_buffer_refused() -> {held_store(W.Buffer{}) == S.Fault{} : S.Value}:
  {==}

def held_store_reading_refused() -> {held_store(W.Reading{}) == S.Fault{} : S.Value}:
  {==}

def held_store_holding_refused() -> {held_store(W.Holding{}) == S.Fault{} : S.Value}:
  {==}

# Stores into the row that the frame holds, before its part closes. The row has
# one column of eight bytes and the frame has sixteen.
def kept_change(body: List<&2,W.Instr>, count: Nat) -> S.Value:
  W.run_procedure(0n,alone(app(framing(),app(body,app([W.Get{1n},W.Load64{}],close_held())))),with_table(W.Unknown{}),0n,
    W.Switch{W.Holding{},W.Keep{Nat.add(19n,count),then_read(4n)}},[0n,1n],8n,48n)

def kept_answer(x: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{x},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}}

def kept_change_honest() -> {kept_change([W.Get{1n},W.Const64{9n},W.Store64{}],3n) == kept_answer(9n) : S.Value}:
  {==}

# A column behind the row makes the row longer, and the rest stays as it was.
def kept_longer_honest() -> {kept_change([W.Get{1n},W.Const64{9n},W.StoreField{True{},W.Groups{8n,0n}}],3n) == kept_answer(42n) : S.Value}:
  {==}

def kept_half_column_refused() -> {kept_change([W.Get{1n},W.Small32{9n},W.Store32{0n}],3n) == S.Fault{} : S.Value}:
  {==}

def kept_inside_column_refused() -> {kept_change([W.Get{1n},W.Small32{9n},W.Store32{4n}],3n) == S.Fault{} : S.Value}:
  {==}

def kept_byte_of_column_refused() -> {kept_change([W.Get{1n},W.True32{},W.StoreByte{}],3n) == S.Fault{} : S.Value}:
  {==}

# The instruction for a byte with a constant offset writes one byte. It must not
# count as a store of the whole column behind the row.
def kept_byte_behind_refused() -> {kept_change([W.Get{1n},W.Small32{9n},W.StoreField{False{},W.Groups{8n,0n}}],3n) == S.Fault{} : S.Value}:
  {==}

def kept_flag_behind_honest() -> {kept_change([W.Get{1n},W.True32{},W.StoreField{False{},W.Groups{8n,0n}}],3n) == kept_answer(42n) : S.Value}:
  {==}

def kept_gap_refused() -> {kept_change([W.Get{1n},W.Small32{9n},W.Store32{12n}],3n) == S.Fault{} : S.Value}:
  {==}

def kept_over_frame_refused() -> {kept_change([W.Get{1n},W.Const64{9n},W.StoreField{True{},W.Groups{16n,0n}}],3n) == S.Fault{} : S.Value}:
  {==}

# The last column has to end in the frame, not only start there.
def kept_across_frame_refused() ->
  {kept_change([W.Get{1n},W.Small32{9n},W.Store32{8n},W.Get{1n},W.Const64{9n},W.StoreField{True{},W.Groups{12n,0n}}],6n) == S.Fault{} : S.Value}:
  {==}

# The copy of a kept row into a table takes all columns in order and nothing else.
def pair_columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Dword{},W.Unknown{}}}

def kept_cells(first: Nat, second: Nat) -> W.Slot:
  W.Cell{first,W.Long{5n},W.Cell{second,W.Full32{6n},W.Unknown{}}}

def kept_fits_honest() -> {W.held_fits(pair_columns(),kept_cells(16n,24n),16n,0n,0n,12n) == True{} : Bool}:
  {==}

def kept_other_start_refused() -> {W.held_fits(pair_columns(),kept_cells(16n,24n),0n,0n,0n,12n) == False{} : Bool}:
  {==}

def kept_shifted_refused() -> {W.held_fits(pair_columns(),kept_cells(16n,28n),16n,0n,0n,12n) == False{} : Bool}:
  {==}

def kept_longer_table_refused() -> {W.held_fits(pair_columns(),kept_cells(16n,24n),16n,0n,0n,16n) == False{} : Bool}:
  {==}

def kept_missing_column_refused() -> {W.held_fits(pair_columns(),W.Cell{16n,W.Long{5n},W.Unknown{}},16n,0n,0n,12n) == False{} : Bool}:
  {==}

def kept_wrong_width_refused() ->
  {W.held_fits(pair_columns(),W.Cell{16n,W.Long{5n},W.Cell{24n,W.Long{6n},W.Unknown{}}},16n,0n,0n,12n) == False{} : Bool}:
  {==}

# A record passed by value has to fill the copied bytes.
def given_size_honest() -> {W.packed_size(kept_cells(0n,8n),0n) == 12n : Nat}:
  {==}

def given_size_gap_refused() -> {W.packed_size(kept_cells(0n,12n),0n) == 0n : Nat}:
  {==}

# A whole packed record follows a single i64 in a new row.
def suffix_case(src: W.Slot, to: Nat, n: W.Slot, first: W.Slot, top: Nat) -> W.Flow:
  W.hold_advance(W.Copy{},W.Push{n,W.Push{src,W.Push{W.Frame{to},W.EmptyStack{}}}},
    W.BaseLocals{},W.Copying{W.Saved{},top,W.Cell{0n,first,W.Unknown{}}},0n,20n)

def first_word() -> W.Slot:
  W.RowData{8n,W.Cell{0n,W.Long{9n},W.Unknown{}}}

def packed_arg() -> W.Slot:
  W.Record{2000n,0n,W.ReadOnly{kept_cells(0n,8n)}}

def suffix_ok() ->
  {suffix_case(packed_arg(),8n,W.Small{12n},first_word(),20n) ==
    W.Fork{True{},W.Run{W.BaseLocals{},W.EmptyStack{},W.Copying{W.Saved{},20n,
      W.Cell{0n,W.RowData{20n,W.Cell{0n,W.Long{9n},kept_cells(8n,16n)}},W.Unknown{}}}},W.Trap{}} : W.Flow}:
  {==}

def denied(f: W.Flow) -> Bool:
  match f:
    case W.Trap{}: True{}
    case W.Fork{False{},yes,W.Trap{}}: True{}
    case _: False{}

def suffix_fails(to: Nat, n: Nat, top: Nat) -> Bool:
  denied(suffix_case(packed_arg(),to,W.Small{n},first_word(),top))

def suffix_overlaps() -> {suffix_fails(7n,12n,20n) == True{} : Bool}:
  {==}

def suffix_after_gap() -> {suffix_fails(9n,12n,21n) == True{} : Bool}:
  {==}

def suffix_short() -> {suffix_fails(8n,8n,20n) == True{} : Bool}:
  {==}

def suffix_long() -> {suffix_fails(8n,16n,24n) == True{} : Bool}:
  {==}

def suffix_beyond_frame() -> {suffix_fails(8n,12n,19n) == True{} : Bool}:
  {==}

def suffix_wrong_first() ->
  {denied(suffix_case(packed_arg(),8n,W.Small{12n},
     W.RowData{8n,W.Cell{0n,W.Full32{9n},W.Unknown{}}},20n)) == True{} : Bool}:
  {==}

def suffix_start(sp: W.Slot, rest: W.Slot) -> Bool:
  denied(W.hold_advance(W.Copy{},W.Push{W.Small{12n},W.Push{packed_arg(),W.Push{W.Frame{8n},W.EmptyStack{}}}},
    W.BaseLocals{},W.Copying{sp,32n,W.Cell{0n,first_word(),rest}},0n,20n))

def suffix_unsaved() -> {suffix_start(W.Unknown{},W.Unknown{}) == True{} : Bool}:
  {==}

def suffix_extra() -> {suffix_start(W.Saved{},W.Cell{20n,first_word(),W.Unknown{}}) == True{} : Bool}:
  {==}

def suffix_source(offset: Nat, data: W.Slot, size: Nat) -> Bool:
  denied(suffix_case(W.Record{2000n,offset,W.ReadOnly{data}},8n,W.Small{size},first_word(),20n))

def suffix_inside_record() -> {suffix_source(4n,kept_cells(0n,8n),12n) == True{} : Bool}:
  {==}

def suffix_with_gap() -> {suffix_source(0n,kept_cells(0n,12n),12n) == True{} : Bool}:
  {==}

def suffix_empty() -> {suffix_source(0n,W.Unknown{},0n) == True{} : Bool}:
  {==}

# The copy takes one whole row, from the start of a row.
def held_copy(source: List<&2,W.Instr>, size: Nat, count: Nat) -> S.Value:
  start : List<&2,W.Instr> = [W.ReadFrame{},W.Tee{1n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{1n}]
  W.run_procedure(0n,alone(app(start,app(source,app([W.Small32{size},W.Copy{},W.Get{1n},W.Load64{}],close_held())))),
    with_table(W.Unknown{}),0n,W.Switch{W.Holding{},W.Keep{count,then_read(4n)}},[0n,1n],8n,48n)

def held_copy_honest() ->
  {held_copy(row_at(8n,0n),8n,19n) == held_row(app([W.Get{1n},W.Load64{}],close_held()),then_read(4n)) : S.Value}:
  {==}

def held_part_of_row_refused() -> {held_copy(row_at(8n,0n),4n,19n) == S.Fault{} : S.Value}:
  {==}

def held_two_rows_refused() -> {held_copy(row_at(8n,0n),16n,19n) == S.Fault{} : S.Value}:
  {==}

def held_missing_row_refused() -> {held_copy(row_at(8n,1n),8n,19n) == S.Fault{} : S.Value}:
  {==}

def held_inside_row_refused() ->
  {held_copy(app(row_at(8n,0n),[W.Small32{4n},W.Add32{}]),8n,21n) == S.Fault{} : S.Value}:
  {==}

def held_record_refused() -> {held_copy([W.Get{0n}],8n,9n) == S.Fault{} : S.Value}:
  {==}

# A second copy to the same place would change what is held.
def held_twice_refused() ->
  {held_row(app(app([W.Get{1n}],app(row_at(8n,0n),[W.Small32{8n},W.Copy{},W.Get{1n},W.Load64{}])),close_held()),
    W.Switch{W.Holding{},W.Keep{14n,then_read(4n)}}) == S.Fault{} : S.Value}:
  {==}

def held_end_refused() ->
  {held_row(app([W.Get{1n},W.Small32{8n},W.Add32{},W.Load64{}],close_held()),then_read(6n)) == S.Fault{} : S.Value}:
  {==}

# Moving the pointer back writes nothing. Only code that asks for the
# pointer again could write to the frame, also in a block or a callee.
def held_closed_honest() ->
  {held_row(app(close_held(),[W.Get{1n},W.Load64{}]),then_read(4n))
    == S.Good{S.Pair{S.Word{42n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}} : S.Value}:
  {==}

# Open the frame again and write to its first byte.
def spoiled(+at: Nat) -> List<&2,W.Instr>:
  [W.ReadFrame{},W.Tee{at},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{at},W.True32{},W.StoreByte{}]

def held_body(body: W.Code, limit: Nat, behind: W.Plan) -> S.Value:
  W.run_procedure(0n,steps(framing(),body),with_table(W.Unknown{}),0n,W.Switch{W.Holding{},W.Keep{19n,behind}},[0n,1n],8n,limit)

def held_reopened_refused() ->
  {held_body(alone(app(close_held(),app(spoiled(1n),app([W.Get{1n},W.Load64{}],close_held())))),48n,
    W.Switch{W.Buffer{},W.Keep{14n,W.Arrived{}}}) == S.Fault{} : S.Value}:
  {==}

def held_block_refused() ->
  {held_body(W.Step{W.Get{1n},W.Block{alone(app(close_held(),spoiled(1n))),alone(W.Load64{} <> close_held())}},48n,
    W.Switch{W.Buffer{},W.Keep{5n,W.Arrived{}}}) == S.Fault{} : S.Value}:
  {==}

def held_callee(body: List<&2,W.Instr>) -> S.Value:
  held_body(W.Step{W.Get{1n},W.Call{W.Groups{0n,0n},1n,alone(body),alone(app([W.Get{1n},W.Load64{}],close_held()))}},96n,
    W.Switch{W.Buffer{},W.Keep{6n,W.Arrived{}}})

def held_callee_honest() ->
  {held_callee(Nil{}) == held_row(app([W.Get{1n},W.Load64{}],close_held()),then_read(4n)) : S.Value}:
  {==}

def held_callee_refused() ->
  {held_callee(app([W.Get{0n},W.WriteFrame{}],spoiled(0n))) == S.Fault{} : S.Value}:
  {==}

# A callee with a plan of its own may ask for the pointer. Its frame lies
# above the copy as long as the pointer is still there, and the copy ends
# below it.
def own_frame() -> W.Code:
  alone(app(framing(),[W.Get{1n},W.Load64{},W.Drop{},W.Get{1n},W.WriteFrame{}]))

def framing_of(size: Nat) -> List<&2,W.Instr>:
  app([W.ReadFrame{},W.Tee{1n},W.Small32{size},W.Add32{},W.WriteFrame{},W.Get{1n}],app(row_at(8n,0n),[W.Small32{8n},W.Copy{}]))

def held_lent(size: Nat, before: List<&2,W.Instr>, count: Nat) -> S.Value:
  W.run_procedure(1n,
    steps(framing_of(size),steps(before,W.Step{W.Get{0n},W.Call{W.Groups{0n,0n},1n,own_frame(),alone(app([W.Get{1n},W.Load64{}],close_held()))}})),
    with_table(W.Unknown{}),0n,
    W.Switch{W.Holding{},W.Keep{19n,W.Switch{W.Reading{},W.Keep{count,
      W.LendWhole{[0n,8n],[0n,1n],[0n,0n],0n,then_read(24n),then_read(4n)}}}}},[0n,1n],8n,96n)

def held_lent_honest() ->
  {held_lent(16n,Nil{},1n) == held_row(app([W.Get{1n},W.Load64{}],close_held()),then_read(4n)) : S.Value}:
  {==}

def held_lent_closed_refused() ->
  {held_lent(16n,close_held(),3n) == S.Fault{} : S.Value}:
  {==}

def held_lent_reopened_refused() ->
  {held_lent(16n,[W.ReadFrame{},W.Drop{}],3n) == S.Fault{} : S.Value}:
  {==}

def held_lent_above_refused() ->
  {held_lent(4n,Nil{},1n) == S.Fault{} : S.Value}:
  {==}

# An address behind the copy can't lead back into it.
def held_behind_refused() ->
  {held_row(app(app([W.Get{1n},W.Small32{8n},W.Add32{},W.True32{},W.Sub32{},W.True32{},W.StoreByte{}],[W.Get{1n},W.Load64{}]),close_held()),
    W.Switch{W.Buffer{},W.Keep{11n,W.Arrived{}}}) == S.Fault{} : S.Value}:
  {==}

# An address on the operand stack from before the copy leads nowhere.
def held_operand_refused() ->
  {W.run_procedure(0n,alone(app([W.ReadFrame{},W.Tee{1n},W.Small32{16n},W.Add32{},W.WriteFrame{},W.Get{1n},W.Get{1n}],
      app(row_at(8n,0n),app([W.Small32{8n},W.Copy{},W.Load64{}],close_held())))),
    with_table(W.Unknown{}),0n,W.Switch{W.Holding{},W.Keep{20n,then_read(3n)}},[0n,1n],8n,48n) == S.Fault{} : S.Value}:
  {==}

# The frame of a held row has to be given back too.
def held_kept_refused() ->
  {held_row([W.Get{1n},W.Load64{}],then_read(2n)) == S.Fault{} : S.Value}:
  {==}

# The frame has to be given back before the end.
def frame_kept_refused() ->
  {W.run_procedure(0n,alone([W.ReadFrame{},W.Tee{1n},W.Small32{16n},W.Add32{},W.WriteFrame{}]),with_table(W.Unknown{}),0n,
    W.Switch{W.Reading{},W.Keep{5n,W.Arrived{}}},[0n,1n],8n,48n) == S.Fault{} : S.Value}:
  {==}

# A view of the byte field from a part that only reads ends with it.
def read_view_ends_refused() ->
  {one_byte(W.Switch{W.Reading{},W.Keep{4n,W.Switch{W.Buffer{},W.Keep{15n,W.Arrived{}}}}},load_view(overwrite(read_view()))) == S.Fault{} : S.Value}:
  {==}

# A record passed by value fills a row only as a whole: every field has the
# place and the width of its column, and the sizes agree.
def row_columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Boolean{},W.Unknown{}}}}

def given(at: Nat, value: W.Slot, rest: W.Slot) -> W.Slot:
  W.Cell{0n,W.Long{5n},W.Cell{at,value,rest}}

def flag_last(b: Bool) -> W.Slot:
  W.Cell{12n,W.Flag{b},W.Unknown{}}

def growing_rows() -> W.State:
  W.Writing{W.Saved{},Nil{},Nil{},0n,0n,13n,W.Area{0n,W.BaseLocals{},W.Building{13n,1n,row_columns(),row_columns(),Nil{},Nil{},False{},Nil{}}}}

def pushed_value(fields: W.Slot, size: Nat) -> W.Flow:
  W.transfer(W.Record{1000n,0n,W.ReadOnly{fields}},growing_rows(),size,W.Frontier{0n,13n},W.BaseLocals{},W.EmptyStack{})

def fits(f: W.Flow) -> Bool:
  match f:
    case W.Fork{b,yes,no}: b
    case _: False{}

def value_fits(b: Bool) -> {fits(pushed_value(given(8n,W.Full32{6n},flag_last(b)),13n)) == True{} : Bool}:
  {==}

def value_cells(b: Bool) ->
  {W.last_first(W.given_row(row_columns(),given(8n,W.Full32{6n},flag_last(b))),Nil{})
    == [S.Scalar{Bool.pick(Nat,b,1n,0n)},S.Scalar{6n},S.Scalar{5n}] : List<&2,S.Cell>}:
  {==}

def value_size_refused(b: Bool) -> {fits(pushed_value(given(8n,W.Full32{6n},flag_last(b)),12n)) == False{} : Bool}:
  {==}

def value_width_refused(b: Bool) -> {fits(pushed_value(given(8n,W.Small{6n},flag_last(b)),13n)) == False{} : Bool}:
  {==}

def value_place_refused(b: Bool) -> {fits(pushed_value(given(9n,W.Full32{6n},flag_last(b)),13n)) == False{} : Bool}:
  {==}

def value_field_missing() -> {fits(pushed_value(given(8n,W.Full32{6n},W.Unknown{}),13n)) == False{} : Bool}:
  {==}

# A constructor writes the columns of a new row in place, one after the
# other. Each store has to hit the next column with its width.
def when(b: Bool, f: W.Flow) -> W.Flow:
  match b:
    case True{}: f
    case False{}: W.Trap{}

def placed(at: Nat, size: Nat, value: W.Slot, f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,W.Run{ls,s,state},no}: when(b,W.fresh_column(at,size,value,ls,s,state))
    case W.Run{ls,s,state}: W.fresh_column(at,size,value,ls,s,state)
    case _: W.Trap{}

def reserved_rows(stride: Nat, room: Nat) -> W.Flow:
  W.Run{W.BaseLocals{},W.EmptyStack{},
    W.Writing{W.Saved{},Nil{},Nil{},0n,0n,room,W.Area{0n,W.BaseLocals{},W.Building{stride,1n,row_columns(),row_columns(),Nil{},Nil{},False{},Nil{}}}}}

def first_placed(stride: Nat, room: Nat) -> W.Flow:
  placed(0n,8n,W.Long{5n},reserved_rows(stride,room))

def second_placed() -> W.Flow:
  placed(8n,4n,W.Full32{6n},first_placed(13n,13n))

# The columns of the finished row, the last one first.
def new_cells(f: W.Flow) -> List<&2,S.Cell>:
  match f:
    case W.Fork{True{},W.Run{ls,s,W.Writing{sp,a,b,n,pos,cap,W.Area{top,mem,W.Building{stride,rows,layout,cols,xs,cells,True{},data}}}},no}: cells
    case _: Nil{}

def placed_honest(b: Bool) ->
  {new_cells(placed(12n,1n,W.Flag{b},second_placed()))
    == [S.Scalar{Bool.pick(Nat,b,1n,0n)},S.Scalar{6n},S.Scalar{5n}] : List<&2,S.Cell>}:
  {==}

# The row does not count as written before its last column.
def placed_unfinished() -> {new_cells(second_placed()) == Nil{} : List<&2,S.Cell>}:
  {==}

def placed_order_refused() -> {fits(placed(8n,4n,W.Full32{6n},reserved_rows(13n,13n))) == False{} : Bool}:
  {==}

def placed_gap_refused(b: Bool) -> {fits(placed(12n,1n,W.Flag{b},first_placed(13n,13n))) == False{} : Bool}:
  {==}

def placed_twice_refused() -> {fits(placed(0n,8n,W.Long{6n},first_placed(13n,13n))) == False{} : Bool}:
  {==}

def placed_width_refused() -> {fits(placed(8n,8n,W.Long{6n},first_placed(13n,13n))) == False{} : Bool}:
  {==}

def placed_value_refused() -> {fits(placed(8n,4n,W.Long{6n},first_placed(13n,13n))) == False{} : Bool}:
  {==}

# A push that reserved less than a row, and a row with bytes behind its
# last column.
def placed_room_refused() -> {fits(first_placed(13n,12n)) == False{} : Bool}:
  {==}

def placed_end_refused(b: Bool) ->
  {fits(placed(12n,1n,W.Flag{b},placed(8n,4n,W.Full32{6n},first_placed(14n,14n)))) == False{} : Bool}:
  {==}

# A row that was begun in place takes no copy over its first columns.
def copied_over(f: W.Flow, fields: W.Slot) -> W.Flow:
  match f:
    case W.Fork{b,yes,no}: when(b,copied_over(yes,fields))
    case W.Run{ls,s,state}: W.transfer(W.Record{1000n,0n,W.ReadOnly{fields}},state,13n,W.Frontier{0n,13n},ls,s)
    case _: W.Trap{}

def copied_over_honest(b: Bool) ->
  {fits(copied_over(reserved_rows(13n,13n),given(8n,W.Full32{6n},flag_last(b)))) == True{} : Bool}:
  {==}

def copied_over_refused(b: Bool) ->
  {fits(copied_over(first_placed(13n,13n),given(8n,W.Full32{6n},flag_last(b)))) == False{} : Bool}:
  {==}

# A store with a constant offset hits the column that lies there. One that
# leaves the row, or that is narrower than the column, faults.
def pair_table() -> W.Locals:
  receiver(W.Cell{0n,W.Long{7n},W.Cell{8n,W.Header{2000n,W.Rows{3000n,16n,
    W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}},[[41n,42n],[43n,44n]]}},W.Unknown{}}})

def beside_start(store: W.Instr) -> S.Value:
  W.run_procedure(0n,
    alone([W.Get{0n},W.Small32{8n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Const64{0n},W.Wrap64{},W.Small32{4n},W.Shl32{},W.Add32{},W.Const64{9n},store]),
    pair_table(),0n,opened(13n,W.Arrived{}),[0n,1n],8n,0n)

def beside_start_honest() ->
  {beside_start(W.StoreNext64{}) == S.Good{S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[41n,9n],[43n,44n]]},S.EmptyRecord{}}}} : S.Value}:
  {==}

def beside_start_row_refused() -> {beside_start(W.StoreField{True{},W.Groups{16n,0n}}) == S.Fault{} : S.Value}:
  {==}

def beside_start_middle_refused() -> {beside_start(W.StoreField{True{},W.Groups{4n,0n}}) == S.Fault{} : S.Value}:
  {==}

def beside_start_byte_refused() -> {beside_start(W.StoreField{False{},W.Groups{8n,0n}}) == S.Fault{} : S.Value}:
  {==}

# Both arms of a condition have a plan of their own. Here only the first
# arm calls. The test is a parameter, so both answers count.
def tested(b: Bool, fields: W.Slot) -> W.Locals:
  W.SetAt{1n,W.Flag{b},receiver(fields)}

def nine_then(rest: List<&2,W.Instr>) -> W.Code:
  W.Step{W.Get{0n},W.Call{W.Groups{0n,0n},1n,store_nine(),alone(rest)}}

def lend_first(rest: W.Plan) -> W.Plan:
  W.Keep{1n,W.LendWhole{[0n],[0n],[0n],0n,kept(3n),rest}}

def chosen(b: Bool, first: List<&2,W.Instr>, second: List<&2,W.Instr>, yes: W.Plan, no: W.Plan) -> S.Value:
  W.run_procedure(1n,W.Step{W.Get{1n},W.If32{nine_then(first),alone(second),W.End{}}},tested(b,number(7n)),0n,
    W.Switch{W.Scalars{},W.Keep{1n,W.Between{yes,no,W.Arrived{}}}},[0n],1n,0n)

def chosen_honest(b: Bool) ->
  {chosen(b,[W.Get{1n}],[W.Get{1n}],lend_first(kept(1n)),W.Keep{1n,W.Arrived{}}) ==
    S.choose(S.bit(b),S.Good{S.Pair{S.Bit{True{}},S.Field{0n,S.Word{9n},S.EmptyRecord{}}}},
      S.Good{S.Pair{S.Bit{False{}},S.Field{0n,S.Word{7n},S.EmptyRecord{}}}}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The plan of the other arm doesn't fit.
def chosen_other_plan() -> {chosen(True{},[W.Get{1n}],[W.Get{1n}],W.Keep{1n,W.Arrived{}},W.Keep{1n,W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

# An arm that leaves its value below another one, and one that leaves by a branch.
def chosen_two_values() -> {chosen(True{},[W.Get{1n},W.Get{1n}],[W.Get{1n}],lend_first(kept(2n)),W.Keep{1n,W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

def chosen_branch() -> {chosen(True{},[W.Get{1n},W.Br{0n}],[W.Get{1n}],lend_first(kept(2n)),W.Keep{1n,W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

# Without a result the arms end empty. A branch to the end of the arm, or
# to the end of the block around it, goes on there. The 5 stays below.
def leaving(b: Bool, depth: Nat) -> S.Value:
  W.run_procedure(1n,
    W.Block{W.Step{W.Const64{5n},W.Step{W.Get{1n},W.IfElse{nine_then([W.Br{depth}]),alone([W.Get{0n},W.Const64{8n},W.Store64{}]),
      alone([W.Set{2n},W.Get{0n},W.Get{2n},W.Store64{}])}}},W.End{}},
    tested(b,number(7n)),0n,
    W.Within{W.Switch{W.Scalars{},W.Keep{2n,W.Between{lend_first(kept(1n)),W.Keep{3n,W.Arrived{}},kept(4n)}}},W.Arrived{}},[0n],1n,0n)

def leaving_arm(b: Bool) -> {leaving(b,0n) == S.Good{S.Field{0n,S.Word{5n},S.EmptyRecord{}}} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def leaving_block(b: Bool) ->
  {leaving(b,1n) == S.choose(S.bit(b),S.Good{S.Field{0n,S.Word{9n},S.EmptyRecord{}}},S.Good{S.Field{0n,S.Word{5n},S.EmptyRecord{}}}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The address of a row that waits below the condition is gone behind it,
# since an arm can replace the rows.
def waiting_row(below: List<&2,W.Instr>, kept_first: Nat, behind: List<&2,W.Instr>, last: Nat) -> S.Value:
  W.run_procedure(1n,steps(below,W.Step{W.Get{1n},W.IfElse{nine_then([]),W.End{},alone(behind)}}),
    tested(True{},W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),W.Unknown{}}}),0n,
    W.Switch{W.Cells{},W.Keep{kept_first,W.Between{lend_first(W.Arrived{}),W.Arrived{},W.Switch{W.Cells{},W.Keep{last,W.Arrived{}}}}}},[0n,1n],8n,0n)

def waiting_row_refused() -> {waiting_row(row_at(8n,0n),12n,[W.Const64{6n},W.Store64{}],2n) == S.Fault{} : S.Value}:
  {==}

def waiting_row_honest() ->
  {waiting_row([],1n,app(row_at(8n,0n),[W.Const64{6n},W.Store64{}]),13n) ==
    S.Good{S.Field{0n,S.Word{9n},S.Field{1n,S.Table{[[6n]]},S.EmptyRecord{}}}} : S.Value}:
  {==}

# A function with its own proof only states how much stack it uses. Once the
# pointer went back, its frame would lie over the copied row.
def stated(shape: S.Shape, use: Nat) -> W.Code:
  alone([W.Known{W.Complete{},shape,0n,W.Needed{Nil{},Nil{},Nil{},0n,use}}])

def with_answers() -> W.Locals:
  W.SetAt{0n,W.Record{1000n,0n,W.Cell{0n,W.Long{7n},W.Cell{8n,numbers(2000n,3000n),W.Unknown{}}}},
    W.SetAt{5n,W.Flag{True{}},W.AnswersAt{0n,S.EmptyRecord{},W.BaseLocals{}}}}

def read_copy() -> W.Code:
  alone([W.Drop{},W.Get{1n},W.Load64{}])

def copy_and_row() -> S.Value:
  S.Good{S.Pair{S.Word{42n},S.Field{0n,S.Word{7n},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}}

def held_stated(shape: S.Shape, use: Nat, plan: W.Plan) -> S.Value:
  W.run_procedure(1n,steps(app(framing(),close_held()),W.Call{W.Groups{0n,0n},0n,stated(shape,use),read_copy()}),with_answers(),0n,
    W.Switch{W.Holding{},W.Keep{19n,W.Switch{W.Reading{},plan}}},[0n,1n],8n,96n)

def held_stated_honest() -> {held_stated(S.Numeral{},0n,W.Keep{6n,W.Arrived{}}) == copy_and_row() : S.Value}:
  {==}

def held_stated_refused() -> {held_stated(S.Numeral{},48n,W.Keep{6n,W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

# The answer of a function that may change the record, but no field here.
def changing() -> S.Shape:
  S.Joint{S.Numeral{},S.Nothing{}}

def lend_nothing() -> W.Plan:
  W.LendWhole{[],[],[],0n,W.Arrived{},then_read(3n)}

def held_lent_stated_honest() -> {held_stated(changing(),0n,W.Keep{2n,lend_nothing()}) == copy_and_row() : S.Value}:
  {==}

def held_lent_stated_refused() -> {held_stated(changing(),48n,W.Keep{2n,lend_nothing()}) == S.Fault{} : S.Value}:
  {==}

# Both arms move the pointer back, and the call stands behind the condition.
def held_arms(use: Nat) -> S.Value:
  W.run_procedure(1n,
    steps(app(framing(),[W.Get{5n}]),W.If32{alone([W.Get{1n},W.WriteFrame{},W.True32{}]),alone([W.Get{1n},W.WriteFrame{},W.False32{}]),
      W.Step{W.Drop{},W.Call{W.Groups{0n,0n},0n,stated(changing(),use),read_copy()}}}),with_answers(),0n,
    W.Switch{W.Holding{},W.Keep{19n,W.Switch{W.Reading{},W.Keep{1n,
      W.Between{W.Keep{3n,W.Arrived{}},W.Keep{3n,W.Arrived{}},W.Keep{1n,lend_nothing()}}}}}},[0n,1n],8n,96n)

def held_arms_honest() -> {held_arms(0n) == copy_and_row() : S.Value}:
  {==}

def held_arms_refused() -> {held_arms(48n) == S.Fault{} : S.Value}:
  {==}

# A writer with its own proof gets the buffer and numbers, and its answer is
# the whole buffer. The caller has to lend the free bytes that this proof asks
# for, and only a buffer that is open.
def two_bytes(xs: List<&2,Nat>) -> S.Atom:
  S.Buffer{xs,Nil{}}

def one_answer() -> S.Atom:
  S.Pair{S.Pair{S.Pair{two_bytes([8n,9n]),S.Pair{S.Word{5n},S.EmptyRecord{}}},two_bytes([8n,9n,53n])},S.EmptyRecord{}}

def told_call(shape: S.Shape, needs: W.Needs, given: Nat, plan: W.Plan) -> S.Value:
  W.run_procedure(0n,
    steps([W.Get{0n},W.Load32{0n},W.Const64{given}],
      W.Call{W.Groups{0n,0n},2n,alone([W.Known{W.Given{W.AsNumber{},0n,W.Given{W.AsNumber{},1n,W.Complete{}}},shape,0n,needs}]),W.End{}}),
    W.SetAt{0n,W.Record{1000n,0n,W.Cell{0n,W.Header{2000n,W.Packed{3000n,2n,[8n,9n]}},W.Unknown{}}},
      W.AnswersAt{0n,one_answer(),W.BaseLocals{}}},0n,
    W.Switch{W.Buffer{},W.Keep{3n,plan}},[0n],8n,48n)

def told_writer(shape: S.Shape, needs: W.Needs, lent: Nat, given: Nat, plan: W.Plan) -> S.Value:
  told_call(shape,needs,given,W.LendAnswer{lent,plan})

def told_room(room: Nat, stack: Nat) -> W.Needs:
  W.Needed{Nil{},Nil{},Nil{},room,stack}

def told_writer_honest() ->
  {told_writer(S.Octets{},told_room(6n,48n),6n,5n,W.Arrived{}) == S.Good{S.Field{0n,S.Buffer{[8n,9n,53n],[]},S.EmptyRecord{}}} : S.Value}:
  {==}

# One free byte less than the writer's own proof asks for.
def told_room_refused() -> {told_writer(S.Octets{},told_room(6n,0n),5n,5n,W.Arrived{}) == S.Fault{} : S.Value}:
  {==}

# More free bytes than the caller has itself.
def told_reserve_refused() -> {told_writer(S.Octets{},told_room(6n,0n),9n,5n,W.Arrived{}) == S.Fault{} : S.Value}:
  {==}

# More stack than the module leaves.
def told_stack_refused() -> {told_writer(S.Octets{},told_room(6n,49n),6n,5n,W.Arrived{}) == S.Fault{} : S.Value}:
  {==}

# A writer that also asks for free rows would change more than its buffer.
def told_rows_refused() -> {told_writer(S.Octets{},W.Needed{Nil{},Nil{},[1n],6n,0n},6n,5n,W.Arrived{}) == S.Fault{} : S.Value}:
  {==}

# An answer of another form doesn't stand for a buffer.
def told_form_refused() -> {told_writer(S.Numeral{},told_room(6n,0n),6n,5n,W.Arrived{}) == S.Fault{} : S.Value}:
  {==}

# The step for a writer that runs takes no answer in its place.
def told_step_refused() ->
  {told_call(S.Octets{},told_room(6n,0n),5n,W.LendBytes{6n,W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

# The answer belongs to its argument.
def told_other_argument() -> S.Value:
  told_writer(S.Octets{},told_room(6n,0n),6n,4n,W.Arrived{})

def told_other_argument_refused() ->
  {told_other_argument() == S.Good{S.Field{0n,S.Buffer{[],[]},S.EmptyRecord{}}} : S.Value}:
  {==}

# The address of the record waits on the stack while a call writes 9 through it.
def waiting(first: List<&2,W.Instr>, n: Nat, after: W.Code, plan: W.Plan) -> S.Value:
  W.run_procedure(1n,steps(first,W.Step{W.Get{0n},W.Call{W.Groups{0n,0n},1n,store_nine(),after}}),with_table(W.Unknown{}),0n,
    W.Switch{W.Cells{},W.Keep{n,W.LendWhole{[0n],[0n],[0n],0n,kept(3n),plan}}},[0n,1n],8n,48n)

def waited(x: Nat) -> S.Value:
  S.Good{S.Field{0n,S.Word{x},S.Field{1n,S.Table{[[42n]]},S.EmptyRecord{}}}}

def add_one(+i: Nat) -> List<&2,W.Instr>:
  [W.Get{i},W.Get{i},W.Load64{},W.Const64{1n},W.Add64{},W.Store64{}]

# A second call gets the address, and sees what the first one wrote.
def waiting_call_honest() ->
  {waiting([W.Get{0n}],2n,W.Call{W.Groups{0n,0n},1n,alone(add_one(0n)),W.End{}},
    W.LendWhole{[0n],[0n],[0n],0n,kept(6n),W.Arrived{}}) == waited(10n) : S.Value}:
  {==}

# In a local, the address leads to the fields that the next part opens.
def waiting_local_honest() ->
  {waiting([W.Get{0n}],2n,alone(W.Set{2n} <> add_one(2n)),
    W.Switch{W.Scalars{},W.Keep{1n,W.Switch{W.Scalars{},W.Keep{6n,W.Arrived{}}}}}) == waited(10n) : S.Value}:
  {==}

# On the stack it leads to nothing: what the caller read is out of date.
def waiting_load_refused() ->
  {waiting([W.Get{0n}],2n,alone([W.Load64{}]),W.Switch{W.Scalars{},W.Keep{1n,W.Arrived{}}}) == S.Fault{} : S.Value}:
  {==}

def waiting_store_refused() ->
  {waiting([W.Get{0n}],2n,alone([W.Const64{3n},W.Store64{}]),W.Switch{W.Scalars{},W.Keep{2n,W.Arrived{}}}) == S.Fault{} : S.Value}:
  {==}

# A row can move while the call runs, so its address does not wait.
def waiting_row_address_refused() ->
  {waiting(row_at(8n,0n),12n,W.Call{W.Groups{0n,0n},1n,store_nine(),W.End{}},
    W.LendWhole{[0n],[0n],[0n],0n,kept(3n),W.Arrived{}}) == S.Fault{} : S.Value}:
  {==}

# The same below a block that changes the record.
def waiting_block(xs: List<&2,W.Instr>, n: Nat) -> S.Value:
  W.run_procedure(1n,W.Step{W.Get{0n},W.Block{nine_then([]),alone(xs)}},with_table(W.Unknown{}),0n,
    W.Switch{W.Scalars{},W.Keep{1n,W.Within{W.Keep{1n,W.LendWhole{[0n],[0n],[0n],0n,kept(3n),W.Arrived{}}},
      W.Switch{W.Scalars{},W.Keep{n,W.Arrived{}}}}}},[0n,1n],8n,48n)

def waiting_block_honest() -> {waiting_block([W.Drop{}],1n) == waited(9n) : S.Value}:
  {==}

def waiting_block_load_refused() -> {waiting_block([W.Load64{}],1n) == S.Fault{} : S.Value}:
  {==}
