import Base
import ./ImageTypeRule.bend as X
import ./Bits.bend as B
import ./Signed.bend as Z
import ./RunRule.bend as R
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
  11n

def size_id() -> Nat:
  12n

def size_hit() -> Nat:
  13n

def size_at() -> Nat:
  14n

def size_class() -> Nat:
  15n

def size_cursor() -> Nat:
  16n

def size_row() -> Nat:
  17n

def root_owner() -> Nat:
  21n

def root_id() -> Nat:
  22n

def set_owner() -> Nat:
  25n

def set_id() -> Nat:
  26n

def set_shift() -> Nat:
  27n

def set_value() -> Nat:
  28n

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

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.fn712270(v0,v1,v2)

def root_index() -> Nat:
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}

# The guarded body may be the entry or a nested call. Capture assigns
# its locals in the same order after the caller's bindings.
def slot(k: Nat) -> Nat:
  4n+k

def guarded() -> G.Expr:
  C.body2()

def get_body() -> G.Expr:
  C.body3()

def get_index() -> Nat:
  3n

def size_index() -> Nat:
  4n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk2(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done2(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move2(p,i,field,link,text,ok)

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
  0n

def ty_array() -> Nat:
  2n

def a_var() -> Nat:
  8n

def f_pad() -> Nat:
  11n

def tf_optional() -> Nat:
  1n

def type_u8() -> Nat:
  14n

def ty_bool() -> Nat:
  15n

# Only a non-optional reference with negative length forwards the element.
def select(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> X.Reply:
  +skip : X.Reply = X.Flagged{False{},ys}
  Bool.pick(X.Reply,Nat.is_eq(S.cell(row,0n),7n),
    Bool.pick(X.Reply,Cmp.is_lt(Z.compare(S.cell(row,11n),0n)),
      Bool.pick(X.Reply,Nat.is_eq(B.masked(64n,S.cell(row,5n),2n),0n),R.run(p,xs,ys,S.cell(row,1n)),skip),skip),skip)

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  Bool.pick(X.Reply,Cmp.is_ge(Z.compare(i,0n)),
    Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),select(p,xs,ys,S.row_at(ys,i)),X.Failed{}),X.Flagged{False{},ys})

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(p,xs,ys,i))
