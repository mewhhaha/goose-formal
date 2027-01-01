import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Code that names a module variable by its address. Each refused body stands
# next to the honest one. The variables are a number at 1048 and an array of
# numbers at 1024. Memory holds them 24 bytes apart, the machine 64.

def steps(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case x <> rest: W.Step{x,steps(rest,tail)}

def alone(xs: List<&2,W.Instr>) -> W.Code:
  steps(xs,W.End{})

def places() -> W.Places:
  W.Place{0n,8n,0n,64n,W.Place{24n,8n,0n,128n,W.NoPlace{}}}

def numbers() -> W.Slot:
  W.Inline{W.Rows{3000n,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[5n],[6n]]}}

def read() -> W.Locals:
  W.SetAt{0n,W.Long{9n},W.VariablesAt{places(),
    W.Record{1000n,0n,W.Cell{64n,numbers(),W.Cell{128n,W.Long{7n},W.Unknown{}}}},W.BaseLocals{}}}

def written() -> W.Locals:
  W.SetAt{0n,W.Long{9n},W.VariablesAt{W.Place{24n,8n,0n,128n,W.Place{32n,8n,0n,192n,W.NoPlace{}}},
    W.Record{1000n,0n,W.Cell{128n,W.Long{7n},W.Cell{192n,W.Long{8n},W.Unknown{}}}},W.BaseLocals{}}}

def value(xs: List<&2,W.Instr>) -> S.Value:
  W.run(alone(xs),read(),0n)

# Functions that store to a module variable run by a plan.
def after(count: Nat, xs: List<&2,W.Instr>) -> S.Value:
  W.run_module(0n,alone(xs),written(),0n,W.Switch{W.Cells{},W.Keep{count,W.Arrived{}}},[1n,2n],0n,0n)

def fields(x: Nat, y: Nat) -> S.Value:
  S.Good{S.Field{1n,S.Word{x},S.Field{2n,S.Word{y},S.EmptyRecord{}}}}

def number_read() ->
  {value([W.Variable32{24n,8n,0n},W.Load64{}]) == S.Good{S.Word{7n}} : S.Value}:
  {==}

# Repeated shifts truncate the first result before applying the second.
# Their counts are masked separately. A total of 64 can lose every bit.
def twice_shifted(left: Nat,right: Nat) -> S.Value:
  value([W.Variable32{24n,8n,0n},W.Load64{},W.Const64{left},W.Shl64{},W.Const64{right},W.Shl64{}])

def masked_counts() -> {twice_shifted(65n,66n) == S.word(56n) : S.Value}:
  {==}

def second_shift(+x: Nat,+a: Nat,+b: Nat) ->
  {W.shl64(W.Shifted64{x,a},b) == W.Shifted64{W.shifted_value(x,a),b} : W.Slot}:
  {==}

def length_read() ->
  {value([W.Variable32{0n,8n,0n},W.Load64{},W.Count64{},W.Shr64{}]) == S.Good{S.Word{2n}} : S.Value}:
  {==}

# No variable starts at this address.
def other_address_refused() ->
  {value([W.Variable32{32n,8n,0n},W.Load64{}]) == S.Fault{} : S.Value}:
  {==}

def inner_address_refused() ->
  {value([W.Variable32{28n,8n,0n},W.Load64{}]) == S.Fault{} : S.Value}:
  {==}

# The same bytes read as a plain constant give no address of a variable.
def plain_constant_refused() ->
  {value([W.Static32{24n,8n,0n},W.Load64{}]) == S.Fault{} : S.Value}:
  {==}

# The machine lists the number 64 bytes behind the array. Memory does not.
def step_by_addition_refused() ->
  {value([W.Variable32{0n,8n,0n},W.Small32{64n},W.Add32{},W.Load64{}]) == S.Fault{} : S.Value}:
  {==}

def real_distance_refused() ->
  {value([W.Variable32{0n,8n,0n},W.Small32{24n},W.Add32{},W.Load64{}]) == S.Fault{} : S.Value}:
  {==}

# An address is no number.
def compared_address_refused() ->
  {value([W.Variable32{24n,8n,0n},W.Eqz32{}]) == S.Fault{} : S.Value}:
  {==}

def widened_address_refused() ->
  {value([W.Variable32{24n,8n,0n},W.Extend32{}]) == S.Fault{} : S.Value}:
  {==}

def number_written() ->
  {after(3n,[W.Variable32{24n,8n,0n},W.Get{0n},W.Store64{}]) == fields(9n,8n) : S.Value}:
  {==}

def second_written() ->
  {after(3n,[W.Variable32{32n,8n,0n},W.Get{0n},W.Store64{}]) == fields(7n,9n) : S.Value}:
  {==}

# The value read after a store is the stored one.
def store_seen() ->
  {after(7n,[W.Variable32{24n,8n,0n},W.Get{0n},W.Store64{},W.Variable32{32n,8n,0n},W.Variable32{24n,8n,0n},W.Load64{},W.Store64{}])
    == fields(9n,9n) : S.Value}:
  {==}

def other_store_refused() ->
  {after(3n,[W.Variable32{40n,8n,0n},W.Get{0n},W.Store64{}]) == S.Fault{} : S.Value}:
  {==}

def stored_address_refused() ->
  {after(3n,[W.Variable32{24n,8n,0n},W.Variable32{32n,8n,0n},W.Store64{}]) == S.Fault{} : S.Value}:
  {==}
