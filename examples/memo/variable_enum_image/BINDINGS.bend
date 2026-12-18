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
  12n

def size_id() -> Nat:
  13n

def size_hit() -> Nat:
  14n

def size_at() -> Nat:
  15n

def size_class() -> Nat:
  16n

def size_cursor() -> Nat:
  17n

def size_row() -> Nat:
  18n

def root_owner() -> Nat:
  22n

def root_id() -> Nat:
  23n

def set_owner() -> Nat:
  26n

def set_id() -> Nat:
  27n

def set_shift() -> Nat:
  28n

def set_value() -> Nat:
  29n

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

def cached(+r: S.Value,+i: S.Value,+shift: S.Value) -> S.Value:
  S.seq(r,S.seq(i,S.seq(shift,G.execute(C.body3(),
    G.Bind{8n,shift,G.Bind{7n,i,G.Bind{6n,r,G.EmptyEnv{}}}},S.Exact{}))))

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  34n

def image_id() -> Nat:
  35n

def image_type() -> Nat:
  36n

def image_cursor() -> Nat:
  37n

def image_row() -> Nat:
  38n

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  8n

def image() -> G.Expr:
  C.body8()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search4(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin4(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  4n

def type_id() -> Nat:
  5n

def type_hit() -> Nat:
  9n

def type_kind() -> Nat:
  10n

def type_answer() -> Nat:
  11n

def type_pair() -> Nat:
  33n

def classify() -> G.Expr:
  C.body2()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.callee1(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

def root_index() -> Nat:
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}
