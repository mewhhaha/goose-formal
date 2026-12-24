import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# Concrete names in this capture, model and compiled body.
# The shared proofs check these bindings against the executed trees.

# Slots of the two counting writers and of their two append bodies.
def ref_record() -> Nat:
  0n

def ref_wanted() -> Nat:
  1n

def ref_owner() -> Nat:
  2n

def ref_key() -> Nat:
  3n

def ref_at() -> Nat:
  4n

def ref_row() -> Nat:
  5n

def ref_found() -> Nat:
  6n

def ref_counted() -> Nat:
  7n

def ref_old() -> Nat:
  8n

def ref_text() -> Nat:
  9n

def ref_name_text() -> Nat:
  10n

def ref_name_bytes() -> Nat:
  11n

def ref_name_number() -> Nat:
  12n

def ref_copy_text() -> Nat:
  13n

def ref_copy_bytes() -> Nat:
  14n

def ref_pair() -> Nat:
  21n

def ref_number() -> Nat:
  22n

def ref_whole() -> Nat:
  23n

def ref_search_index() -> Nat:
  1n

def ref_count_index() -> Nat:
  2n

def ref_name_index() -> Nat:
  3n

def ref_copy_index() -> Nat:
  4n

def refer() -> G.Expr:
  C.tree()

def naming() -> G.Expr:
  C.body3()

def copying() -> G.Expr:
  C.body4()

def refer_code() -> W.Code:
  T.code()

# The generated model of the outer writer and of its search.
def answer(+r: S.Value,+x: S.Value) -> S.Value:
  M.fn646089(r,x)

def scan(n: Nat,+r: S.Value,+x: S.Value,+at: S.Value) -> S.Value:
  M.scan5(n,r,x,at)

# The addresses of the fixed texts.
type Images is Data:
  Images{closing: Nat, value: Nat, equals: Nat, address: Nat, front: Nat}

def closing(i: Images) -> Nat:
  match i:
    case Images{x,_,_,_,_}: x

def value(i: Images) -> Nat:
  match i:
    case Images{_,x,_,_,_}: x

def equals(i: Images) -> Nat:
  match i:
    case Images{_,_,x,_,_}: x

def address(i: Images) -> Nat:
  match i:
    case Images{_,_,_,x,_}: x

def front(i: Images) -> Nat:
  match i:
    case Images{_,_,_,_,x}: x

def statics(+i: Images) -> W.Locals:
  W.ImageAt{8n,87n,5n,front(i),[71n,82n,101n,102n,32n,103n,95n,118n],
    W.ImageAt{68n,69n,5n,address(i),[103n,95n,114n,101n,102n,40n,38n],
    W.ImageAt{66n,68n,5n,equals(i),[61n],
    W.ImageAt{110n,63n,5n,value(i),[103n,95n,118n],
    W.ImageAt{90n,63n,5n,closing(i),[41n,59n,10n],W.BaseLocals{}}}}}}

# The bytes that are free before the writer starts, after its first
# number and after its second number.
def room() -> Nat:
  150n

def middle() -> Nat:
  78n

def least() -> Nat:
  3n
