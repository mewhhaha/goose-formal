import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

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
  M.query7(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test7(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read7(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key7(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust7(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start7(v0,v1,visit)

def cached(+r: S.Value,+i: S.Value,+shift: S.Value) -> S.Value:
  M.callee0(r,i,shift)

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

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  8n

def image() -> G.Expr:
  C.body8()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search6(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin6(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  7n

def type_id() -> Nat:
  8n

def type_hit() -> Nat:
  9n

def type_kind() -> Nat:
  12n

def type_answer() -> Nat:
  13n

def type_pair() -> Nat:
  35n

def classify() -> G.Expr:
  C.body2()

def type_index() -> Nat:
  2n

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.callee1(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

def root_index() -> Nat:
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}
