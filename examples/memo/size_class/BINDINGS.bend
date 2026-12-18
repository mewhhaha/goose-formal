import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.tree()

def size_owner() -> Nat:
  0n

def size_id() -> Nat:
  1n

def size_hit() -> Nat:
  5n

def size_at() -> Nat:
  6n

def size_class() -> Nat:
  7n

def size_cursor() -> Nat:
  8n

def size_row() -> Nat:
  9n

def root_owner() -> Nat:
  13n

def root_id() -> Nat:
  14n

def set_owner() -> Nat:
  17n

def set_id() -> Nat:
  18n

def set_shift() -> Nat:
  19n

def set_value() -> Nat:
  20n

def gate() -> G.Expr:
  C.gate0()

def step() -> G.Expr:
  C.step0()

def fold() -> G.Expr:
  C.fold0()

def root() -> G.Expr:
  C.body2()

def setter() -> G.Expr:
  C.body3()

def region(fields: G.Expr) -> G.Expr:
  C.region0(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query0(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test0(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read0(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key0(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust0(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start0(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.callee0(v0,v1,v2)

def root_index() -> Nat:
  2n

def setter_index() -> Nat:
  3n

def checks() -> Bool:
  False{}
