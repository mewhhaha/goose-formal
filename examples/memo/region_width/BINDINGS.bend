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
  13n

def size_id() -> Nat:
  14n

def size_hit() -> Nat:
  15n

def size_at() -> Nat:
  16n

def size_class() -> Nat:
  17n

def size_cursor() -> Nat:
  18n

def size_row() -> Nat:
  19n

def root_owner() -> Nat:
  23n

def root_id() -> Nat:
  24n

def set_owner() -> Nat:
  27n

def set_id() -> Nat:
  28n

def set_shift() -> Nat:
  29n

def set_value() -> Nat:
  30n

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
  S.seq(r,S.seq(i,S.seq(shift,G.execute(C.body2(),
    G.Bind{7n,shift,G.Bind{6n,i,G.Bind{5n,r,G.EmptyEnv{}}}},S.Exact{}))))

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  35n

def image_id() -> Nat:
  36n

def image_type() -> Nat:
  37n

def image_cursor() -> Nat:
  38n

def image_row() -> Nat:
  39n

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
  3n

def type_id() -> Nat:
  4n

def type_hit() -> Nat:
  8n

def type_kind() -> Nat:
  11n

def type_answer() -> Nat:
  12n

def type_pair() -> Nat:
  34n

def classify() -> G.Expr:
  C.body1()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.callee0(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

def root_index() -> Nat:
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.callee0(p,i)

# The width query. A caller that contains it numbers its slots, constants
# and callees differently, so the shared proofs ask for each of them.
def region_slot(k: Nat) -> Nat:
  k

def region_mark(k: Nat) -> Nat:
  k

def region_image() -> Nat:
  1n

def region_prepare_index() -> Nat:
  7n

def region_prepare() -> G.Expr:
  C.body7()

def region_structs_gate() -> G.Expr:
  C.gate0a()

def region_structs_step() -> G.Expr:
  C.step0a()

def region_tuples_gate() -> G.Expr:
  C.gate0b()

def region_tuples_step() -> G.Expr:
  C.step0b()

def region_enums_gate() -> G.Expr:
  C.gate0c()

def region_enums_step() -> G.Expr:
  C.step0c()

def region_code() -> G.Expr:
  C.region0(C.fold0a(),C.fold0b(),C.fold0c())

def region_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.query0(plan,mode,r,i,a)

def region_test(mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.test0(mode,r,i,a)
