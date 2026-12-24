import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Which bodies the machine for counting writers refuses. Every refused
# body returns or keeps another number in real memory than the model
# would report without the rule.
def counter(+x: Nat) -> W.Slot:
  W.Cell{0n,W.Header{0n,W.Packed{0n,0n,Nil{}}},W.Cell{25n,W.Long{x},W.Unknown{}}}

def locals() -> W.Locals:
  W.SetAt{0n,W.Record{0n,0n,counter(5n)},W.BaseLocals{}}

def index() -> W.Immediate:
  W.Groups{0n,0n}

def field(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Small32{25n},W.Step{W.Add32{},tail}}}

def store(+x: Nat,+tail: W.Code) -> W.Code:
  field(W.Step{W.Const64{x},W.Step{W.Store64{},tail}})

def load(+tail: W.Code) -> W.Code:
  field(W.Step{W.Load64{},tail})

def answer(end: W.Counted) -> S.Value:
  match end:
    case W.Counted{a,_,W.Ended{_,S.Fault{}}}: S.Fault{}
    case W.Counted{a,record,_}: S.apply(~S.pair,a,W.counted_field(record))

def run(+code: W.Code) -> S.Value:
  answer(W.field_counted(code,locals(),0n,64n))

def pair(+a: Nat,+b: Nat) -> S.Value:
  S.apply(~S.pair,S.word(a),S.word(b))

def counts() -> {run(store(6n,load(W.End{}))) == pair(6n,6n) : S.Value}:
  {==}

def saved() -> {run(load(W.Step{W.Set{1n},store(6n,W.Step{W.Get{1n},W.End{}})})) == pair(5n,6n) : S.Value}:
  {==}

# An address of the record that was taken before the store.
def saved_address() -> {run(field(W.Step{W.Set{1n},store(6n,W.Step{W.Get{1n},W.Step{W.Load64{},W.End{}}})})) == S.Fault{} : S.Value}:
  {==}

def below_block() -> {run(field(W.Block{store(6n,W.End{}),W.Step{W.Load64{},W.End{}}})) == S.Fault{} : S.Value}:
  {==}

def below_arm() -> {run(field(W.Step{W.True32{},W.IfVoid{store(6n,W.End{}),W.Step{W.Load64{},W.End{}}}})) == S.Fault{} : S.Value}:
  {==}

def in_block() -> {run(W.Block{store(6n,W.End{}),load(W.End{})}) == pair(6n,6n) : S.Value}:
  {==}

def in_loop() -> {W.stores_apart(W.Loop{store(6n,W.End{}),W.End{}},False{}) == False{} : Bool}:
  {==}

# A callee stores a second number, which the caller would not see.
def called_store() -> {run(store(6n,W.Step{W.Get{0n},W.Call{index(),1n,store(7n,W.End{}),load(W.End{})}})) == S.Fault{} : S.Value}:
  {==}

def called_read() -> {run(store(6n,W.Step{W.Get{0n},W.Call{index(),1n,load(W.Step{W.Set{1n},W.End{}}),load(W.End{})}})) == pair(6n,6n) : S.Value}:
  {==}

# The bytes before the call are out of sight, and so is their length.
def header_length(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Load64{},W.Step{W.Set{3n},tail}}}}

def hidden_length() -> {answer(W.field_counted(header_length(load(W.End{})),locals(),0n,0n)) == S.Fault{} : S.Value}:
  {==}

def no_room() -> {answer(W.field_counted(load(W.End{}),locals(),0n,0n)) == pair(5n,5n) : S.Value}:
  {==}

# A length read before a call that is set aside.
def number(+tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Const64{5n},W.Call{index(),2n,W.End{},tail}}}}

def below_call() -> {run(W.Step{W.Get{0n},W.Step{W.Load32{0n},W.Step{W.Load32{4n},W.Block{number(W.End{}),W.Step{W.Set{3n},load(W.End{})}}}}}) == S.Fault{} : S.Value}:
  {==}

def called() -> {run(number(load(W.End{}))) == pair(5n,5n) : S.Value}:
  {==}

# The cut between a search and the writes after it.
def cut(+search: W.Code,+writes: W.Code) -> W.Code:
  W.Step{W.ReadFrame{},W.Step{W.Tee{8n},W.Step{W.Small32{24n},W.Step{W.Add32{},W.Step{W.WriteFrame{},
    W.Block{W.Block{search,W.Block{W.Step{W.Get{3n},W.Step{W.Set{9n},W.End{}}},writes}},
      W.Step{W.Get{8n},W.Step{W.WriteFrame{},W.Step{W.Get{2n},W.End{}}}}}}}}}}

def splits(parts: W.Searched) -> Bool:
  match parts:
    case W.Searched{search,found,frame,writes}: True{}
    case W.Whole{}: False{}

def found(parts: W.Searched) -> S.Value:
  match parts:
    case W.Searched{+search,+at,+frame,writes}: W.search_run(search,at,frame,W.BaseLocals{},0n,1n)
    case W.Whole{}: S.Fault{}

def result() -> W.Code:
  W.Step{W.Const64{4n},W.Step{W.Set{3n},W.End{}}}

def plain_search() -> {found(W.search_parts(cut(result(),W.End{}))) == S.word(4n) : S.Value}:
  {==}

def ended_search() -> {found(W.search_parts(cut(W.Step{W.Const64{4n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}},W.End{}))) == S.word(4n) : S.Value}:
  {==}

# This branch goes past the writes.
def skipped_writes() -> {found(W.search_parts(cut(W.Step{W.Const64{4n},W.Step{W.Set{3n},W.Step{W.Br{1n},W.End{}}}},W.End{}))) == S.Fault{} : S.Value}:
  {==}

def reads_pointer() -> {splits(W.search_parts(cut(result(),W.Step{W.ReadFrame{},W.Step{W.Set{7n},W.End{}}}))) == False{} : Bool}:
  {==}

def moves_base() -> {splits(W.search_parts(cut(result(),W.Step{W.Get{7n},W.Step{W.Set{8n},W.End{}}}))) == False{} : Bool}:
  {==}

def keeps_base() -> {splits(W.search_parts(cut(result(),W.Step{W.Get{7n},W.Step{W.Set{6n},W.End{}}}))) == True{} : Bool}:
  {==}

# The callee may use the frame at zero as well.
def reads_base() -> {splits(W.search_parts(cut(result(),W.Step{W.Get{8n},W.Step{W.Set{7n},W.End{}}}))) == False{} : Bool}:
  {==}

# A search may not write an argument, in any of the three ways.
def argument() -> W.Locals:
  W.SetAt{1n,W.Long{5n},W.BaseLocals{}}

def sets_argument() -> {W.keeps(argument(),W.Step{W.Const64{4n},W.Step{W.Set{1n},W.End{}}}) == False{} : Bool}:
  {==}

def tees_argument() -> {W.keeps(argument(),W.Block{W.Step{W.Const64{4n},W.Step{W.Tee{1n},W.End{}}},W.End{}}) == False{} : Bool}:
  {==}

def inverts_argument() -> {W.keeps(argument(),W.Step{W.Ones64{1n},W.End{}}) == False{} : Bool}:
  {==}

def keeps_argument() -> {W.keeps(argument(),W.Step{W.Ones64{2n},W.Step{W.Get{1n},W.End{}}}) == True{} : Bool}:
  {==}

# A nested counting writer gives its record back to the first local.
def nested(+body: W.Code,+before: W.Code,+again: Nat) -> S.Value:
  code : W.Code = W.Step{W.Get{0n},W.Step{W.Set{5n},W.Block{before,W.Step{W.Get{5n},W.Call{index(),1n,body,W.Step{W.Set{6n},W.Step{W.Get{again},W.End{}}}}}}}}
  answer(W.searched_writes(code,3n,8n,locals(),0n,64n,W.Long{4n}))

def nested_count() -> {nested(load(W.Step{W.Set{1n},store(6n,W.Step{W.Get{1n},W.End{}})}),W.End{},6n) == pair(5n,6n) : S.Value}:
  {==}

def lost_receiver() -> {nested(store(6n,load(W.End{})),W.Step{W.Const64{1n},W.Step{W.Set{0n},W.End{}}},6n) == S.Fault{} : S.Value}:
  {==}

def moved_receiver() -> {nested(store(6n,load(field(W.Step{W.Set{0n},W.End{}}))),W.End{},6n) == S.Fault{} : S.Value}:
  {==}
