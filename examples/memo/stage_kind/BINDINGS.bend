import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body5()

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
  C.gate5()

def step() -> G.Expr:
  C.step5()

def fold() -> G.Expr:
  C.fold5()

def root() -> G.Expr:
  C.body6()

def setter() -> G.Expr:
  C.body7()

def region(fields: G.Expr) -> G.Expr:
  C.region5(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query5(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test5(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read5(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key5(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust5(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start5(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.fn712270(v0,v1,v2)

def root_index() -> Nat:
  6n

def setter_index() -> Nat:
  7n

def checks() -> Bool:
  True{}

# The guarded scan nested in cc_self_run.
def slot(k: Nat) -> Nat:
  7n+k

def guarded() -> G.Expr:
  C.body3()

def get_body() -> G.Expr:
  C.body4()

def get_index() -> Nat:
  4n

def size_index() -> Nat:
  5n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk10(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done10(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move10(p,i,field,link,text,ok)

def width(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712481(p,i)

def guard_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713000(p,i)

# Constant ordinals are determined independently by each capture.
def ty_struct() -> Nat:
  4n

def ty_int() -> Nat:
  5n

def ty_ref() -> Nat:
  6n

def ty_array() -> Nat:
  1n

def a_var() -> Nat:
  9n

def f_pad() -> Nat:
  12n

def tf_optional() -> Nat:
  15n

def type_u8() -> Nat:
  16n

def ty_bool() -> Nat:
  17n

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  54n

def image_id() -> Nat:
  55n

def image_type() -> Nat:
  56n

def image_cursor() -> Nat:
  57n

def image_row() -> Nat:
  58n

def pad_index() -> Nat:
  12n

def image_index() -> Nat:
  10n

def image() -> G.Expr:
  C.body10()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search4(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin4(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  47n

def type_id() -> Nat:
  48n

def type_hit() -> Nat:
  49n

def type_kind() -> Nat:
  50n

def type_answer() -> Nat:
  51n

def type_pair() -> Nat:
  53n

def classify() -> G.Expr:
  C.body9()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.callee3(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

# Raw calls receive an already evaluated word.
def self_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.callee1(p,i)

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.callee3(p,i)

# The cc_self_run frame around the guarded scan.
def run_owner() -> Nat:
  5n

def run_id() -> Nat:
  6n

def run_array() -> Nat:
  1n

def run_grow() -> Nat:
  2n

def run_child() -> Nat:
  3n

# Slots and callees of cc_stage_kind itself.
def kind() -> G.Expr:
  C.body1()

def kind_owner() -> Nat:
  2n

def kind_id() -> Nat:
  3n

def a_shrink() -> Nat:
  3n

def stage_kind() -> Nat:
  4n

def stage_run() -> Nat:
  44n

def stage_size() -> Nat:
  45n

def stage_pair() -> Nat:
  46n

def stage_answer() -> Nat:
  60n

def stage_tag() -> Nat:
  1n

def stage_self() -> Nat:
  2n

def stage_image() -> Nat:
  9n

def run() -> G.Expr:
  C.body2()
