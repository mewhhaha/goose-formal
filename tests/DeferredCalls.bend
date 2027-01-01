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

def set_aside(end: W.Ended) -> Nat:
  match end:
    case W.Ended{calls,_}: W.deferred(calls)

def aside(+code: W.Code) -> Nat:
  set_aside(W.field_ended(code,locals(),0n,4096n))

def direct() -> {fails(number(number(W.End{}))) == False{} : Bool}:
  {==}

def in_block() -> {fails(W.Block{number(W.End{}),number(W.End{})}) == False{} : Bool}:
  {==}

# A helper gets the output field and passes it on.
def helper() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Const64{5n},W.Call{index(),2n,W.End{},W.End{}}}}

def helped(+code: W.Code,+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Call{index(),1n,code,tail}}}

def in_helper() -> {fails(helped(helper(),W.End{})) == False{} : Bool}:
  {==}

def in_inner_helper() -> {fails(helped(W.Step{W.Get{0n},W.Call{index(),1n,helper(),W.End{}}},W.End{})) == False{} : Bool}:
  {==}

# The caller of a helper with such a call may not keep an operand, and a
# helper obeys the rule about arms.
def operand_above_helper() -> {fails(W.Step{W.Get{1n},helped(helper(),W.Step{W.Set{2n},W.End{}})}) == True{} : Bool}:
  {==}

def operand_above_plain_helper() -> {fails(W.Step{W.Get{1n},helped(W.End{},W.Step{W.Set{2n},W.End{}})}) == False{} : Bool}:
  {==}

def helper_arm() -> {fails(helped(W.Step{W.True32{},W.IfVoid{helper(),W.End{}}},W.End{})) == True{} : Bool}:
  {==}

def helper_first_arm() -> {fails(helped(W.Step{W.True32{},W.IfElse{helper(),W.End{},W.End{}}},W.End{})) == True{} : Bool}:
  {==}

def helper_plain_arms() -> {fails(helped(W.Step{W.True32{},W.IfElse{W.End{},W.End{},W.End{}}},W.End{})) == False{} : Bool}:
  {==}

# The machine enters a loop with a turn of its own, where a call runs in
# place. So this one is not refused, but it is not set aside either.
def helper_loop() -> {aside(helped(W.Loop{helper(),W.End{}},W.End{})) == 0n : Nat}:
  {==}

def helper_plain_loop() -> {fails(helped(W.Loop{W.End{},W.End{}},W.End{})) == False{} : Bool}:
  {==}

# Nor may the helper keep an operand below a block with the call, or give
# a value back.
def helper_below_block() -> {fails(helped(W.Step{W.Const64{5n},W.Block{helper(),W.Step{W.Set{2n},W.End{}}}},W.End{})) == True{} : Bool}:
  {==}

def helper_block() -> {fails(helped(W.Block{helper(),W.End{}},W.End{})) == False{} : Bool}:
  {==}

def valued() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Const64{5n},W.Call{index(),2n,W.End{},W.Step{W.Const64{6n},W.End{}}}}}

def helper_with_value() -> {fails(helped(valued(),W.Step{W.Set{2n},W.End{}})) == True{} : Bool}:
  {==}

def plain_helper_with_value() -> {fails(helped(W.Step{W.Const64{6n},W.End{}},W.Step{W.Set{2n},W.End{}})) == False{} : Bool}:
  {==}

# The same helper is fine when it makes no call.
def empty_helper() -> {fails(W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Call{index(),1n,W.End{},W.End{}}}}) == False{} : Bool}:
  {==}

def below_block() -> {fails(W.Step{W.Get{1n},W.Block{number(W.End{}),W.Step{W.Set{2n},W.End{}}}}) == True{} : Bool}:
  {==}

def operand_block() -> {fails(W.Step{W.Get{1n},W.Step{W.Set{2n},W.Block{number(W.End{}),W.End{}}}}) == False{} : Bool}:
  {==}

# A call above other operands runs in place and is not set aside.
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

# The text also grows when a helper makes the call. Its callers all lose
# the lengths that they read before.
def stale_after_helper() -> {fails(length(helped(helper(),use()))) == True{} : Bool}:
  {==}

def stale_cursor_after_helper() -> {fails(cursor(helped(helper(),use()))) == True{} : Bool}:
  {==}

def fresh_after_plain_helper() -> {fails(length(helped(W.End{},use()))) == False{} : Bool}:
  {==}

def stale_in_the_middle() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{4n},W.Step{W.Set{3n},W.Step{W.Get{0n},W.Call{index(),1n,helper(),use()}}}}}

def stale_between_helpers() -> {fails(helped(stale_in_the_middle(),W.End{})) == True{} : Bool}:
  {==}

def fresh_in_the_middle() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{4n},W.Step{W.Set{3n},W.Step{W.Get{0n},W.Call{index(),1n,W.End{},use()}}}}}

def fresh_between_helpers() -> {fails(helped(fresh_in_the_middle(),W.End{})) == False{} : Bool}:
  {==}

def number_after_helper() -> {fails(helped(helper(),W.Step{W.Get{1n},W.Step{W.Set{4n},W.End{}}})) == False{} : Bool}:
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

# The same rules hold for a writer's own output argument.
def buffer(+room: Nat,+code: W.Code) -> W.Ended:
  +out : W.Slot = W.Output{0n,[7n],room,W.Unknown{}}
  W.buffer_ended(code,out,W.SetAt{1n,W.Long{5n},W.SetAt{0n,out,W.BaseLocals{}}},0n)

def own_number(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{index(),2n,W.End{},tail}}}

def own_exact_room() -> {stopped(buffer(128n,own_number(own_number(W.End{})))) == False{} : Bool}:
  {==}

def own_short_room() -> {stopped(buffer(127n,own_number(own_number(W.End{})))) == True{} : Bool}:
  {==}

def own_length() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load64{},W.Step{W.Set{2n},W.End{}}}}

def own_hidden_length() -> {stopped(buffer(0n,own_length())) == True{} : Bool}:
  {==}

def own_no_room() -> {stopped(buffer(0n,W.End{})) == False{} : Bool}:
  {==}

def other_argument() -> {stopped(W.buffer_ended(W.End{},W.Long{0n},locals(),0n)) == True{} : Bool}:
  {==}

# A writer that reads records keeps its output at another position.
def beside_locals() -> W.Locals:
  W.SetAt{0n,W.Record{0n,0n,W.Unknown{}},W.BaseLocals{}}

def beside(+out: W.Slot,+code: W.Code) -> W.Ended:
  W.beside_ended(code,out,beside_locals(),0n,1n)

def lent(+room: Nat) -> W.Slot:
  W.Output{0n,[7n],room,W.Unknown{}}

def beside_number(+tail: W.Code) -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Const64{5n},W.Call{index(),2n,W.End{},tail}}}

def beside_exact_room() -> {stopped(beside(lent(128n),beside_number(beside_number(W.End{})))) == False{} : Bool}:
  {==}

def beside_short_room() -> {stopped(beside(lent(127n),beside_number(beside_number(W.End{})))) == True{} : Bool}:
  {==}

def beside_length() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Load64{},W.Step{W.Set{2n},W.End{}}}}

def beside_hidden_length() -> {stopped(beside(lent(0n),beside_length())) == True{} : Bool}:
  {==}

def beside_no_room() -> {stopped(beside(lent(0n),W.End{})) == False{} : Bool}:
  {==}

def beside_other_argument() -> {stopped(beside(W.Long{0n},W.End{})) == True{} : Bool}:
  {==}

# A table reads the same after written bytes and after a call that is set
# aside. One that gets new rows does not.
def written(+image: W.Slot) -> W.State:
  W.Writing{W.Saved{},[7n],Nil{},1n,1n,64n,W.Area{0n,W.BaseLocals{},image}}

def table(end: W.Flow) -> Bool:
  match end:
    case W.Run{ls,W.Push{W.Rows{base,width,same,rows},W.EmptyStack{}},state}: True{}
    case _: False{}

def after(+columns: W.Slot,+image: W.Slot) -> Bool:
  table(W.packed_load(W.Rows{0n,8n,columns,Nil{}},W.BaseLocals{},W.EmptyStack{},written(image)))

def called() -> W.Slot:
  W.DeferredCall{W.End{},5n,0n,Nil{},W.Unknown{}}

def table_after_bytes() -> {after(W.Unknown{},W.Unknown{}) == True{} : Bool}:
  {==}

def table_after_call() -> {after(W.Unknown{},called()) == True{} : Bool}:
  {==}

def reserved_after_bytes() -> {after(W.Reserved{W.Unknown{}},W.Unknown{}) == False{} : Bool}:
  {==}

def reserved_after_call() -> {after(W.Reserved{W.Unknown{}},called()) == False{} : Bool}:
  {==}

def table_beside_other_image() -> {after(W.Unknown{},W.Static{0n,0n,0n}) == False{} : Bool}:
  {==}

# A standalone writer supplies the output header and one i64. Its
# reply depends on both the bytes already appended and the exact word.
def print_args() -> W.Passed:
  W.Given{W.AsPlain{},0n,W.Given{W.AsNumber{},1n,W.Complete{}}}

def print_needs() -> W.Needs:
  W.Needed{Nil{},Nil{},Nil{},2n,72n}

def print_body() -> W.Code:
  W.Step{W.Known{print_args(),S.Octets{},3n,print_needs()},W.End{}}

def print_inputs(values: List<&2,Nat>, digit: S.Atom) -> W.Locals:
  key : S.Atom = S.Pair{S.Buffer{values,Nil{}},S.Pair{digit,S.EmptyRecord{}}}
  answer : S.Atom = S.Pair{S.Pair{key,S.Buffer{[9n],Nil{}}},S.EmptyRecord{}}
  W.AnswersAt{3n,answer,W.BaseLocals{}}

def posted(i: Nat,j: Nat,k: Nat) -> W.State:
  W.Writing{W.Saved{},[1n],[2n],i,j,k,W.Area{0n,W.BaseLocals{},W.Unknown{}}}

def printing(+k: Nat) -> W.Slot:
  W.Output{7n,[1n],k,W.Unknown{}}

def operands(x: W.Slot,more: W.Stack) -> W.Stack:
  W.Push{x,W.Push{printing(3n),more}}

def publish(need: W.Needs,i: Nat,j: Nat,k: Nat) -> S.Value:
  W.observe(W.print_word(print_inputs([1n,2n],S.Word{8n}),7n,W.Long{8n},print_args(),3n,need,posted(i,j,k)))

def published() -> {publish(print_needs(),1n,1n,3n) == S.buffer([9n]) : S.Value}:
  {==}

def counts_and_room() ->
  {[publish(print_needs(),0n,1n,3n),publish(print_needs(),1n,0n,3n),publish(print_needs(),1n,1n,2n),
    publish(W.Needed{Nil{},Nil{},[1n],2n,72n},1n,1n,3n)] ==
   [S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

def sent(stack: W.Stack,x: S.Atom) -> S.Value:
  W.observe(W.print_call(print_body(),2n,stack,posted(1n,1n,3n),print_inputs([1n,2n],x),0n,W.Trap{}))

def compact_missing() ->
  {sent(operands(W.Limit{True{},0n},W.EmptyStack{}),S.Limit{True{},0n}) == S.buffer([9n]) : S.Value}:
  {==}

def wrong_operands() ->
  {[sent(operands(W.Small{8n},W.EmptyStack{}),S.Word{8n}),
    sent(operands(W.Long{8n},W.Push{W.Long{2n},W.EmptyStack{}}),S.Word{8n}),
    sent(W.Push{W.Long{8n},W.Push{W.Long{7n},W.EmptyStack{}}},S.Word{8n})] ==
   [S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

def stale_print(v: W.Slot) -> W.Slot:
  before : W.Locals = W.SetAt{5n,v,W.BaseLocals{}}
  W.get(W.current_output(before,W.Output{7n,[9n],0n,W.Unknown{}}),5n)

def refreshed_locals() ->
  {[stale_print(W.Used{1n,3n}),stale_print(W.Pool{}),stale_print(W.Address{7n,0n,[1n]}),
    stale_print(printing(3n)),stale_print(W.Long{8n})] ==
   [W.Unknown{},W.Unknown{},W.Unknown{},W.Output{7n,[9n],0n,W.Unknown{}},W.Long{8n}] : List<&2,W.Slot>}:
  {==}

def standalone_print() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Get{2n},W.Call{index(),2n,print_body(),W.End{}}}}

def run_print(code: W.Code,position: Nat) -> S.Value:
  ls : W.Locals = W.SetAt{1n,printing(2n),W.SetAt{2n,W.Long{8n},print_inputs([1n],S.Word{8n})}}
  W.print_run(code,ls,0n,position)

def print_block() ->
  {run_print(W.Block{standalone_print(),W.End{}},1n) == S.buffer([9n]) : S.Value}:
  {==}

def print_location() ->
  {[run_print(standalone_print(),0n),
    run_print(W.Step{W.Get{2n},W.Block{standalone_print(),W.Step{W.Set{3n},W.End{}}}},1n),
    run_print(W.Step{W.False32{},W.IfVoid{standalone_print(),W.End{}}},1n),
    run_print(W.Loop{standalone_print(),W.End{}},1n),
    run_print(W.Call{index(),0n,standalone_print(),W.End{}},1n),
    run_print(print_body(),1n)] ==
   [S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}
