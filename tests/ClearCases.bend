import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Code that removes every row of a table. The record holds two arrays of
# numbers and a scalar. The first array is in the record itself, the second
# one is reached through a pointer. Each refused body stands next to the
# honest one, with the same plan and the same limits.

def steps(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case x <> rest: W.Step{x,steps(rest,tail)}

def length(xs: List<&2,W.Instr>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: 1n+length(rest)

def words(ptr: Nat, +xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{ptr,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

def record() -> W.Slot:
  W.Record{1000n,0n,
    W.Cell{0n,W.Inline{words(3000n,[[5n],[6n]])},
    W.Cell{24n,W.Header{4000n,words(5000n,[[7n]])},
    W.Cell{32n,W.Long{9n},
    W.Cell{40n,W.Inline{W.DirectSlice{6000n,2n,[65n,66n]}},W.Unknown{}}}}}}

# One part of the plan, then the code that needs it.
def cleared(+at: Nat, +xs: List<&2,W.Instr>) -> S.Value:
  W.run_procedure(0n,steps(xs,W.End{}),W.SetAt{0n,record(),W.BaseLocals{}},0n,
    W.Switch{W.Clearing{at},W.Keep{length(xs),W.Arrived{}}},[0n,1n,2n,3n],0n,0n)

def twice(+first: List<&2,W.Instr>, +second: List<&2,W.Instr>, +at: Nat) -> S.Value:
  W.run_procedure(0n,steps(first,steps(second,W.End{})),W.SetAt{0n,record(),W.BaseLocals{}},0n,
    W.Switch{W.Clearing{0n},W.Keep{length(first),W.Switch{W.Clearing{at},W.Keep{length(second),W.Arrived{}}}}},[0n,1n,2n,3n],0n,0n)

def fields(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, n: Nat) -> S.Value:
  S.Good{S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},S.Field{2n,S.Word{n},S.Field{3n,S.View{0n,2n,[65n,66n]},S.EmptyRecord{}}}}}}

def after(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  fields(xs,ys,9n)

def empty() -> List<&2,W.Instr>:
  [W.Get{0n},W.False32{},W.Store32{4n}]

def rewound() -> List<&2,W.Instr>:
  [W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}]

def inside() -> List<&2,W.Instr>:
  [W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}]

def behind() -> List<&2,W.Instr>:
  [W.Get{0n},W.Load32{24n},W.Set{1n},W.Get{1n},W.False32{},W.Store32{4n},
   W.Get{1n},W.Load32{8n},W.Get{1n},W.Load32{0n},W.Store32{0n}]

def in_the_record() -> {cleared(0n,inside()) == after(Nil{},[[7n]]) : S.Value}:
  {==}

def through_a_pointer() -> {cleared(24n,behind()) == after([[5n],[6n]],Nil{}) : S.Value}:
  {==}

def both_tables() -> {twice(inside(),behind(),24n) == after(Nil{},Nil{}) : S.Value}:
  {==}

def same_table() -> {twice(inside(),inside(),0n) == after(Nil{},[[7n]]) : S.Value}:
  {==}

# The length of the bytes in the record goes into the scalar.
def byte_length() ->
  {W.run_procedure(0n,steps([W.Get{0n},W.Small32{32n},W.Add32{},W.Get{0n},W.Small32{40n},W.Add32{},W.Load64{},W.Count64{},W.Shr64{},W.Store64{}],W.End{}),
    W.SetAt{0n,record(),W.BaseLocals{}},0n,W.Switch{W.Cells{},W.Keep{10n,W.Arrived{}}},[0n,1n,2n,3n],0n,0n) == fields([[5n],[6n]],[[7n]],2n) : S.Value}:
  {==}

# Clearing the table that the plan names, and not another one.
def other_table_refused() -> {cleared(24n,inside()) == S.Fault{} : S.Value}:
  {==}

def other_pointer_refused() -> {cleared(0n,behind()) == S.Fault{} : S.Value}:
  {==}

def scalar_refused() -> {cleared(32n,inside()) == S.Fault{} : S.Value}:
  {==}

# The cursor of the arena has to follow the length, and only after it.
def old_cursor_refused() -> {cleared(0n,empty()) == S.Fault{} : S.Value}:
  {==}

def old_length_refused() -> {cleared(0n,rewound()) == S.Fault{} : S.Value}:
  {==}

def wrong_order_refused() ->
  {cleared(0n,[W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n},W.Get{0n},W.False32{},W.Store32{4n}]) == S.Fault{} : S.Value}:
  {==}

def split_refused() -> {twice(empty(),rewound(),0n) == S.Fault{} : S.Value}:
  {==}

def nothing_refused() -> {cleared(0n,Nil{}) == S.Fault{} : S.Value}:
  {==}

# A length other than zero, and a length at another place of the header.
def one_row_refused() ->
  {cleared(0n,[W.Get{0n},W.True32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}]) == S.Fault{} : S.Value}:
  {==}

def other_word_refused() ->
  {cleared(0n,[W.Get{0n},W.False32{},W.Store32{0n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}]) == S.Fault{} : S.Value}:
  {==}

# The cursor becomes the start of the other array, or of the arena.
def other_start_refused() ->
  {cleared(0n,[W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{24n},W.Load32{0n},W.Store32{0n}]) == S.Fault{} : S.Value}:
  {==}

def own_arena_refused() ->
  {cleared(0n,[W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{8n},W.Store32{0n}]) == S.Fault{} : S.Value}:
  {==}

# The arena of the other array gets the start of this one.
def other_arena_refused() ->
  {cleared(0n,[W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{24n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}]) == S.Fault{} : S.Value}:
  {==}

# Neither the length nor the rows can be read while the table is cleared,
# and a pointer to the old rows does not survive.
def length_read_refused() ->
  {cleared(0n,[W.Get{0n},W.Load32{4n},W.Drop{},W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}])
    == S.Fault{} : S.Value}:
  {==}

def row_read_refused() ->
  {cleared(0n,[W.Get{0n},W.Load32{0n},W.Load64{},W.Drop{},W.Get{0n},W.False32{},W.Store32{4n},W.Get{0n},W.Load32{8n},W.Get{0n},W.Load32{0n},W.Store32{0n}])
    == S.Fault{} : S.Value}:
  {==}

# The same local, filled before the clear and used after it.
def kept(+use: List<&2,W.Instr>) -> S.Value:
  W.run_procedure(0n,steps([W.Get{0n},W.Small32{24n},W.Add32{},W.Load32{0n},W.Load64{},W.Wrap64{},W.Set{2n}],steps(behind(),steps(use,W.End{}))),W.SetAt{0n,record(),W.BaseLocals{}},0n,
    W.Switch{W.Cells{},W.Keep{7n,W.Switch{W.Clearing{24n},W.Keep{11n,W.Switch{W.Cells{},W.Keep{length(use),W.Arrived{}}}}}}},[0n,1n,2n,3n],0n,0n)

def unused_pointer() -> {kept(Nil{}) == after([[5n],[6n]],Nil{}) : S.Value}:
  {==}

def kept_pointer_refused() -> {kept([W.Get{2n},W.Load64{},W.Drop{}]) == S.Fault{} : S.Value}:
  {==}
