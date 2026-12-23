import Base
import ./CodeSplit.bend as C
import ./Semantics.bend as S
import ./Wasm.bend as W

# The loops of type_index_sync and the code behind each of them.
def main(+code: W.Code) -> W.Code:
  C.block(20n,code)

def rebuild(+code: W.Code) -> W.Code:
  C.block(1n,main(code))

def double(+code: W.Code) -> W.Code:
  C.body(C.block(41n,rebuild(code)))

def relink(+code: W.Code) -> W.Code:
  C.body(C.block(146n,rebuild(code)))

def append(+code: W.Code) -> W.Code:
  C.body(C.block(2n,main(code)))

def pair() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

def identity() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Column{24n,3n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}}}}}

def fields(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat,
           d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat) -> W.Slot:
  W.Entry{20n,5n,W.Header{h0,W.Rows{d0,180n,identity(),t}},
    W.Entry{68n,16n,W.Header{h1,W.Rows{d1,16n,W.Growable{68n,pair()},a}},
    W.Entry{72n,17n,W.Header{h2,W.Rows{d2,16n,W.Growable{72n,pair()},b}},
    W.Entry{76n,18n,W.Long{n},W.Unknown{}}}}}

# The machine state between two visits of a loop.
def again(ok: Bool, fields: W.Slot, x: W.Slot, y: W.Slot) -> W.IndexTurn:
  Bool.pick(W.IndexTurn,ok,W.AgainIndex{fields,x,y},W.BadIndex{})

# A nested update succeeds if it returns both tables.
def both(+result: S.Value) -> Bool:
  Bool.and(W.has_table(S.member(result,16n)),Bool.and(W.has_table(S.member(result,17n)),True{}))

def buckets(result: S.Value) -> List<&2,List<&2,Nat>>:
  W.table_rows(S.member(result,16n))

def links(result: S.Value) -> List<&2,List<&2,Nat>>:
  W.table_rows(S.member(result,17n))

# The record that a nested update receives.
def view(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, d1: Nat, h1: Nat, d2: Nat, h2: Nat) -> W.Slot:
  W.Entry{68n,16n,W.Header{h1,W.Rows{d1,16n,W.SliceAt{68n,pair()},a}},
    W.Entry{72n,17n,W.Header{h2,W.Rows{d2,16n,W.SliceAt{72n,pair()},b}},W.Unknown{}}}

def nested(+body: W.Code, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, i: Nat, r: Nat,
           d1: Nat, h1: Nat, d2: Nat, h2: Nat, m: Nat) -> S.Value:
  W.walk(body,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.Mutable{r,0n,view(a,b,d1,h1,d2,h2)},W.BaseLocals{}}},m,b)
