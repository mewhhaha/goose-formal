import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# A record with an i64, an i32 and a flag, and a table with the same
# three columns. A store must cover exactly the field at its address.
def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Boolean{},W.Unknown{}}}}

def fields() -> W.Slot:
  W.Entry{0n,0n,W.Long{5n},W.Entry{8n,1n,W.Full32{6n},W.Entry{12n,2n,W.Flag{False{}},
    W.Entry{16n,3n,W.Inline{W.Rows{0n,13n,W.SliceAt{16n,columns()},[[1n,2n,0n],[3n,4n,0n]]}},W.Unknown{}}}}}

def after(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Editing{W.Saved{},cells}}: W.snapshot(cells)
    case _: S.Fault{}

def write(i: W.Instr, v: W.Slot, to: W.Slot) -> S.Value:
  after(W.step(i,W.Push{v,W.Push{to,W.EmptyStack{}}},W.BaseLocals{},W.Editing{W.Saved{},fields()},0n))

def field(at: Nat) -> W.Slot:
  W.Mutable{0n,at,fields()}

def cell(at: Nat) -> W.Slot:
  W.Existing{1n,W.RowData{13n,W.SliceAt{16n,columns()}},at}

def record(a: Nat, c: Bool, xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.word(a),S.put(1n,S.word(6n),S.put(2n,S.bit(c),S.put(3n,S.table(xs),S.blank()))))

def old() -> List<&2,List<&2,Nat>>:
  [[1n,2n,0n],[3n,4n,0n]]

# The addresses are right, so the refusals below come from the widths.
def reaches() -> {[write(W.Store64{},W.Long{7n},field(0n)), write(W.StoreByte{},W.Flag{True{}},field(12n)),
                   write(W.Store64{},W.Long{7n},cell(0n)), write(W.Store32{0n},W.Full32{7n},cell(8n)),
                   write(W.StoreByte{},W.Flag{True{}},cell(12n))]
               == [record(7n,False{},old()), record(5n,True{},old()),
                   record(5n,False{},[[1n,2n,0n],[7n,4n,0n]]), record(5n,False{},[[1n,2n,0n],[3n,7n,0n]]),
                   record(5n,False{},[[1n,2n,0n],[3n,4n,1n]])] : List<&2,S.Value>}:
  {==}

# One byte of an i32 or i64 field.
def byte_of_field() -> {[write(W.StoreByte{},W.Full32{7n},field(8n)), write(W.StoreByte{},W.AllOnes32{},field(8n)),
                         write(W.StoreByte{},W.Small{7n},field(8n)), write(W.StoreByte{},W.Flag{True{}},field(0n)),
                         write(W.StoreByte{},W.Limit{True{},1n},field(0n))]
                     == [S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

# A store of eight bytes that also covers the next field.
def past_field() -> {[write(W.Store64{},W.Long{7n},field(8n)), write(W.Store64{},W.Limit{True{},1n},field(8n)),
                      write(W.Store64{},W.Limit{True{},1n},field(12n))]
                  == [S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

def rows() -> {[write(W.StoreByte{},W.AllOnes32{},cell(8n)), write(W.StoreByte{},W.Full32{7n},cell(8n)),
                write(W.Store32{0n},W.AllOnes32{},cell(0n)), write(W.Store32{0n},W.AllOnes32{},cell(12n)),
                write(W.Store32{4n},W.AllOnes32{},cell(0n)), write(W.Store64{},W.Limit{True{},1n},cell(8n)),
                write(W.Store64{},W.Limit{True{},0n},cell(8n)), write(W.Store64{},W.Limit{True{},1n},cell(4n))]
            == [S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}

# A byte that is no flag. The compiler still spells the bytes 0 and 1 as flags.
def octet(i: W.Instr, v: W.Slot) -> S.Value:
  +cells : W.Slot = W.Entry{0n,0n,W.Small{5n},W.Unknown{}}
  after(W.step(i,W.Push{v,W.Push{W.Mutable{0n,0n,cells},W.EmptyStack{}}},W.BaseLocals{},W.Editing{W.Saved{},cells},0n))

def one(n: Nat) -> S.Value:
  S.put(0n,S.word(n),S.blank())

def octets() -> {[octet(W.StoreByte{},W.Small{7n}), octet(W.StoreByte{},W.Flag{False{}}), octet(W.StoreByte{},W.Flag{True{}}),
                  octet(W.Store32{0n},W.Flag{False{}}), octet(W.Store64{},W.Long{0n}), octet(W.StoreByte{},W.Full32{7n})]
              == [one(7n),one(0n),one(1n),S.Fault{},S.Fault{},S.Fault{}] : List<&2,S.Value>}:
  {==}
