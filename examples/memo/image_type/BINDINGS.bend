import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body3()

def size_owner() -> Nat:
  10n

def size_id() -> Nat:
  11n

def size_hit() -> Nat:
  12n

def size_at() -> Nat:
  13n

def size_class() -> Nat:
  14n

def size_cursor() -> Nat:
  15n

def size_row() -> Nat:
  16n

def root_owner() -> Nat:
  20n

def root_id() -> Nat:
  21n

def set_owner() -> Nat:
  24n

def set_id() -> Nat:
  25n

def set_shift() -> Nat:
  26n

def set_value() -> Nat:
  27n

def gate() -> G.Expr:
  C.gate3()

def step() -> G.Expr:
  C.step3()

def fold() -> G.Expr:
  C.fold3()

def root() -> G.Expr:
  C.body4()

def setter() -> G.Expr:
  C.body5()

def region(fields: G.Expr) -> G.Expr:
  C.region3(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query4(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test4(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read4(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key4(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust4(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start4(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.callee0(v0,v1,v2)

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  32n

def image_id() -> Nat:
  33n

def image_type() -> Nat:
  34n

def image_cursor() -> Nat:
  35n

def image_row() -> Nat:
  36n

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  7n

def image() -> G.Expr:
  C.body7()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search3(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin3(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  0n

def type_id() -> Nat:
  1n

def type_hit() -> Nat:
  5n

def type_kind() -> Nat:
  8n

def type_answer() -> Nat:
  9n

def type_pair() -> Nat:
  31n

def classify() -> G.Expr:
  C.tree()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.run(xs,ys,i)

def root_index() -> Nat:
  4n

def setter_index() -> Nat:
  5n

def checks() -> Bool:
  True{}
