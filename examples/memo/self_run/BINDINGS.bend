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
  9n

def size_id() -> Nat:
  10n

def size_hit() -> Nat:
  11n

def size_at() -> Nat:
  12n

def size_class() -> Nat:
  13n

def size_cursor() -> Nat:
  14n

def size_row() -> Nat:
  15n

def root_owner() -> Nat:
  19n

def root_id() -> Nat:
  20n

def set_owner() -> Nat:
  23n

def set_id() -> Nat:
  24n

def set_shift() -> Nat:
  25n

def set_value() -> Nat:
  26n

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
  M.fn712270(v0,v1,v2)

def root_index() -> Nat:
  4n

def setter_index() -> Nat:
  5n

def checks() -> Bool:
  True{}

# The guarded body may be the entry or a nested call. Capture assigns
# its locals in the same order after the caller's bindings.
def slot(k: Nat) -> Nat:
  2n+k

def guarded() -> G.Expr:
  C.body1()

def get_body() -> G.Expr:
  C.body2()

def get_index() -> Nat:
  2n

def size_index() -> Nat:
  3n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk1(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done1(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move1(p,i,field,link,text,ok)

def width(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712481(p,i)

def guard_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.callee0(p,i)

# Constant ordinals are determined independently by each capture.
def ty_struct() -> Nat:
  2n

def ty_int() -> Nat:
  3n

def ty_ref() -> Nat:
  4n

def ty_array() -> Nat:
  0n

def a_var() -> Nat:
  7n

def f_pad() -> Nat:
  10n

def tf_optional() -> Nat:
  13n

def type_u8() -> Nat:
  14n

def ty_bool() -> Nat:
  15n
