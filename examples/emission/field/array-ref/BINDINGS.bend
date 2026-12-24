import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M
import ./Target.bend as T
import ./Wasm.bend as W

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body4()

def size_owner() -> Nat:
  14n

def size_id() -> Nat:
  15n

def size_hit() -> Nat:
  16n

def size_at() -> Nat:
  17n

def size_class() -> Nat:
  18n

def size_cursor() -> Nat:
  19n

def size_row() -> Nat:
  20n

def root_owner() -> Nat:
  24n

def root_id() -> Nat:
  25n

def set_owner() -> Nat:
  28n

def set_id() -> Nat:
  29n

def set_shift() -> Nat:
  30n

def set_value() -> Nat:
  31n

def gate() -> G.Expr:
  C.gate4()

def step() -> G.Expr:
  C.step4()

def fold() -> G.Expr:
  C.fold4()

def root() -> G.Expr:
  C.body5()

def setter() -> G.Expr:
  C.body6()

def region(fields: G.Expr) -> G.Expr:
  C.region4(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query13(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test13(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read13(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key13(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust13(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start13(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.fn712270(v0,v1,v2)

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  36n

def image_id() -> Nat:
  37n

def image_type() -> Nat:
  38n

def image_cursor() -> Nat:
  39n

def image_row() -> Nat:
  40n

# Models of the two append functions, cc_ref_temp and cc_set.
def id_model(+out: S.Value,+bytes: S.Value,+x: S.Value) -> S.Value:
  M.fn641311(out,bytes,x)

def text_model(+out: S.Value,+bytes: S.Value) -> S.Value:
  M.fn641112(out,bytes)

def start_model(+r: S.Value) -> S.Value:
  M.fn641985(r)

def set_model(+r: S.Value,+x: S.Value) -> S.Value:
  M.fn644045(r,x)

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  8n

def image() -> G.Expr:
  C.body8()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search12(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin12(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  4n

def type_id() -> Nat:
  5n

def type_hit() -> Nat:
  9n

def type_kind() -> Nat:
  12n

def type_answer() -> Nat:
  13n

def type_pair() -> Nat:
  35n

def classify() -> G.Expr:
  C.body1()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.fn712726(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

def root_index() -> Nat:
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}

# Slots of the two counting writers and of their two append bodies.
def ref_record() -> Nat:
  63n

def ref_wanted() -> Nat:
  64n

def ref_owner() -> Nat:
  65n

def ref_key() -> Nat:
  66n

def ref_at() -> Nat:
  67n

def ref_row() -> Nat:
  68n

def ref_found() -> Nat:
  69n

def ref_counted() -> Nat:
  70n

def ref_old() -> Nat:
  71n

def ref_text() -> Nat:
  72n

def ref_name_text() -> Nat:
  46n

def ref_name_bytes() -> Nat:
  47n

def ref_name_number() -> Nat:
  48n

def ref_copy_text() -> Nat:
  49n

def ref_copy_bytes() -> Nat:
  50n

def ref_pair() -> Nat:
  73n

def ref_number() -> Nat:
  74n

def ref_whole() -> Nat:
  75n

def ref_search_index() -> Nat:
  15n

def ref_count_index() -> Nat:
  16n

def ref_name_index() -> Nat:
  10n

def ref_copy_index() -> Nat:
  11n

def refer() -> G.Expr:
  C.body14()

def naming() -> G.Expr:
  C.body10()

def copying() -> G.Expr:
  C.body11()

def refer_code() -> W.Code:
  T.callee2615()

# The generated model of the outer writer and of its search.
def answer(+r: S.Value,+x: S.Value) -> S.Value:
  M.fn646089(r,x)

def scan(n: Nat,+r: S.Value,+x: S.Value,+at: S.Value) -> S.Value:
  M.scan6(n,r,x,at)

# The addresses of the fixed texts.
type Images is Data:
  Images{closing: Nat, value: Nat, equals: Nat, address: Nat, opening: Nat, front: Nat, zero: Nat, base: Nat}

def closing(i: Images) -> Nat:
  match i:
    case Images{x,_,_,_,_,_,_,_}: x

def value(i: Images) -> Nat:
  match i:
    case Images{_,x,_,_,_,_,_,_}: x

def equals(i: Images) -> Nat:
  match i:
    case Images{_,_,x,_,_,_,_,_}: x

def address(i: Images) -> Nat:
  match i:
    case Images{_,_,_,x,_,_,_,_}: x

def opening(i: Images) -> Nat:
  match i:
    case Images{_,_,_,_,x,_,_,_}: x

def front(i: Images) -> Nat:
  match i:
    case Images{_,_,_,_,_,x,_,_}: x

def zero(i: Images) -> Nat:
  match i:
    case Images{_,_,_,_,_,_,x,_}: x

def base(i: Images) -> Nat:
  match i:
    case Images{_,_,_,_,_,_,_,x}: x

def statics(+i: Images) -> W.Locals:
  W.ImageAt{66n,101n,5n,base(i),[46n,98n,97n,115n,101n,41n,59n,10n],
    W.ImageAt{16n,87n,5n,zero(i),[61n,48n,59n,10n],
    W.ImageAt{8n,87n,5n,front(i),[71n,82n,101n,102n,32n,103n,95n,118n],
    W.ImageAt{77n,69n,5n,opening(i),[103n,95n,114n,101n,102n,40n],
    W.ImageAt{68n,69n,5n,address(i),[103n,95n,114n,101n,102n,40n,38n],
    W.ImageAt{66n,68n,5n,equals(i),[61n],
    W.ImageAt{110n,63n,5n,value(i),[103n,95n,118n],
    W.ImageAt{90n,63n,5n,closing(i),[41n,59n,10n],
    W.BaseLocals{}}}}}}}}}

# The bytes that are free before the writer starts, after its first
# number and after its second number.
def room() -> Nat:
  225n

def middle() -> Nat:
  153n

def least() -> Nat:
  78n
