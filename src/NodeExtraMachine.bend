import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Where the record and its arrays are in memory. The proof uses no fact
# about these numbers.
type Place is Data:
  Place{record: Nat, data0: Nat, head0: Nat, data1: Nat, head1: Nat, data2: Nat, head2: Nat, data3: Nat, head3: Nat}

def record(p: Place) -> Nat:
  match p:
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3}: r

def data(p: Place, i: Nat) -> Nat:
  match p i:
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 0n: d0
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 1n: d1
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 2n: d2
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} _: d3

def head(p: Place, i: Nat) -> Nat:
  match p i:
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 0n: h0
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 1n: h1
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} 2n: h2
    case Place{r,d0,h0,d1,h1,d2,h2,d3,h3} _: h3

def code() -> W.Code:
  Target.code()

# The search that the body calls three times.
def search() -> W.Code:
  Target.search_body()

def number_columns() -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Unknown{}}

def row_columns() -> W.Slot:
  W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Dword{},W.Column{12n,3n,W.Dword{},
    W.Column{16n,4n,W.Dword{},W.Column{20n,5n,W.Dword{},W.Column{24n,6n,W.Word{},W.Unknown{}}}}}}}}

def fields(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +p: Place) -> W.Slot:
  W.Entry{16n,4n,W.Header{head(p,0n),W.Rows{data(p,0n),64n,W.Unknown{},nodes}},
    W.Entry{24n,6n,W.Header{head(p,1n),W.Rows{data(p,1n),4n,W.Growable{24n,number_columns()},slots}},
      W.Entry{28n,7n,W.Header{head(p,2n),W.Rows{data(p,2n),4n,W.Growable{28n,number_columns()},direct}},
        W.Entry{32n,8n,W.Header{head(p,3n),W.Rows{data(p,3n),32n,W.Growable{32n,row_columns()},extras}},
          W.Entry{36n,9n,W.Long{count},W.Unknown{}}}}}}

# The two parameters. The record is only a name in the locals, because its
# fields are in the state.
def entry(+id: Nat, p: Place, fs: W.Slot) -> W.Locals:
  W.SetAt{1n,W.Long{id},W.SetAt{0n,W.Mutable{record(p),0n,fs},W.BaseLocals{}}}

def state(fs: W.Slot) -> W.State:
  W.Linking{W.Plain{W.Saved{}},fs,Nil{},W.Unknown{}}

def start(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: Place) -> W.Flow:
  +fs = fields(nodes,slots,direct,extras,count,p)
  W.Run{entry(id,p,fs),W.EmptyStack{},state(fs)}
