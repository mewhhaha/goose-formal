import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# The flat caller uses query 8 in the model and body 2 in the capture.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body2()

def size_owner() -> Nat:
  7n

def size_id() -> Nat:
  8n

def size_hit() -> Nat:
  9n

def size_at() -> Nat:
  10n

def size_class() -> Nat:
  11n

def size_cursor() -> Nat:
  12n

def size_row() -> Nat:
  13n

def root_owner() -> Nat:
  17n

def root_id() -> Nat:
  18n

def set_owner() -> Nat:
  21n

def set_id() -> Nat:
  22n

def set_shift() -> Nat:
  23n

def set_value() -> Nat:
  24n

def gate() -> G.Expr:
  C.gate2()

def step() -> G.Expr:
  C.step2()

def fold() -> G.Expr:
  C.fold2()

def root() -> G.Expr:
  C.body3()

def setter() -> G.Expr:
  C.body4()

def region(fields: G.Expr) -> G.Expr:
  C.region2(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query8(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test8(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read8(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key8(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust8(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start8(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.callee0(v0,v1,v2)

def root_index() -> Nat:
  3n

def setter_index() -> Nat:
  4n
