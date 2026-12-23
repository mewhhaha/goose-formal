import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Which calls the machine for appends through a record field may set
# aside. The called body does not matter, because it never runs here.
def output() -> W.Slot:
  W.Header{0n,W.Packed{0n,0n,Nil{}}}

def locals() -> W.Locals:
  W.SetAt{1n,W.Long{5n},W.SetAt{0n,W.Record{0n,0n,W.Cell{0n,output(),W.Unknown{}}},W.BaseLocals{}}}

def index() -> W.Immediate:
  W.Groups{0n,0n}

# Load the field and an integer, and call a writer with both.
def number(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Get{1n},W.Call{index(),2n,W.End{},tail}}}}

def stopped(end: W.Ended) -> Bool:
  match end:
    case W.Ended{_,S.Fault{}}: True{}
    case _: False{}

def fails(+code: W.Code) -> Bool:
  stopped(W.field_ended(code,locals(),0n,4096n))

def direct() -> {fails(number(number(W.End{}))) == False{} : Bool}:
  {==}

def in_block() -> {fails(W.Block{number(W.End{}),number(W.End{})}) == False{} : Bool}:
  {==}

# A helper gets the output field and passes it on. Its caller would keep
# the text length that it read before.
def helper() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Const64{5n},W.Call{index(),2n,W.End{},W.End{}}}}

def in_helper() -> {fails(W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Call{index(),1n,helper(),W.End{}}}}) == True{} : Bool}:
  {==}

# The same helper is fine when it makes no call.
def empty_helper() -> {fails(W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Call{index(),1n,W.End{},W.End{}}}}) == False{} : Bool}:
  {==}

def below_block() -> {fails(W.Step{W.Get{1n},W.Block{number(W.End{}),W.Step{W.Set{2n},W.End{}}}}) == True{} : Bool}:
  {==}

def operand_block() -> {fails(W.Step{W.Get{1n},W.Step{W.Set{2n},W.Block{number(W.End{}),W.End{}}}}) == False{} : Bool}:
  {==}

# A call above other operands runs in place and is not set aside.
def set_aside(end: W.Ended) -> Nat:
  match end:
    case W.Ended{calls,_}: W.deferred(calls)

def aside(+code: W.Code) -> Nat:
  set_aside(W.field_ended(code,locals(),0n,4096n))

def both_aside() -> {aside(number(number(W.End{}))) == 2n : Nat}:
  {==}

def below_call() -> {aside(W.Step{W.Get{1n},number(W.Step{W.Set{2n},W.End{}})}) == 0n : Nat}:
  {==}

def below_call_runs() -> {fails(W.Step{W.Get{1n},number(W.Step{W.Set{2n},W.End{}})}) == False{} : Bool}:
  {==}

def in_arm() -> {fails(W.Step{W.True32{},W.IfVoid{number(W.End{}),W.End{}}}) == True{} : Bool}:
  {==}

def in_first_arm() -> {fails(W.Step{W.True32{},W.IfElse{number(W.End{}),W.End{},W.End{}}}) == True{} : Bool}:
  {==}

def in_last_arm() -> {fails(W.Step{W.True32{},W.IfElse{W.End{},number(W.End{}),W.End{}}}) == True{} : Bool}:
  {==}

def plain_arm() -> {fails(W.Step{W.True32{},W.IfVoid{W.End{},W.End{}}}) == False{} : Bool}:
  {==}

# A loop runs its body from the first locals each time.
def in_loop() -> {W.calls_apart(W.Loop{number(W.End{}),W.End{}},False{}) == False{} : Bool}:
  {==}

def in_wide_arm() -> {W.calls_apart(W.If64{number(W.End{}),W.End{},W.End{}},False{}) == False{} : Bool}:
  {==}

def in_word_arm() -> {W.calls_apart(W.If32{W.End{},number(W.End{}),W.End{}},False{}) == False{} : Bool}:
  {==}

# Save the relative length or the end of the text, and read it later.
def length(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Load32{4n},W.Step{W.Set{3n},tail}}}}

def cursor(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Load32{8n},W.Step{W.Load32{0n},W.Step{W.Set{3n},tail}}}}}

def use() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{4n},W.End{}}}

def fresh_length() -> {fails(length(use())) == False{} : Bool}:
  {==}

def fresh_cursor() -> {fails(cursor(use())) == False{} : Bool}:
  {==}

def stale_length() -> {fails(length(number(use()))) == True{} : Bool}:
  {==}

def stale_cursor() -> {fails(cursor(number(use()))) == True{} : Bool}:
  {==}

def stale_after_block() -> {fails(length(W.Block{number(W.End{}),use()})) == True{} : Bool}:
  {==}

def stale_after_jump() -> {fails(length(W.Block{W.Block{number(W.Step{W.Br{1n},W.End{}}),W.End{}},use()})) == True{} : Bool}:
  {==}

def skipped_call() -> {fails(length(W.Block{W.Step{W.Br{0n},number(W.End{})},use()})) == False{} : Bool}:
  {==}

# Every call takes 64 bytes of the reservation.
def short_room() -> {stopped(W.field_ended(number(number(W.End{})),locals(),0n,127n)) == True{} : Bool}:
  {==}

def exact_room() -> {stopped(W.field_ended(number(number(W.End{})),locals(),0n,128n)) == False{} : Bool}:
  {==}

# The length in the header counts bytes that the state does not hold.
# Reading it is a fault, also when nothing is reserved.
def header_length() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Load64{},W.Step{W.Set{3n},W.End{}}}}}

def hidden_length() -> {stopped(W.field_ended(header_length(),locals(),0n,0n)) == True{} : Bool}:
  {==}

def hidden_length_with_room() -> {fails(header_length()) == True{} : Bool}:
  {==}

def no_room() -> {stopped(W.field_ended(W.End{},locals(),0n,0n)) == False{} : Bool}:
  {==}
