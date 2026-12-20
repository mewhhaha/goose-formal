import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Concrete names in this capture and independently extracted model.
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
  M.query3(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test3(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read3(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key3(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust3(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start3(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.callee0(v0,v1,v2)

def root_index() -> Nat:
  3n

def setter_index() -> Nat:
  4n

def checks() -> Bool:
  True{}

# The walk updates one tuple. The stop predicate reads the same pure
# move as the two branches that extract its new local values.
def tmp() -> Nat:
  36n

def scan_test() -> G.Expr:
  G.Let{30n, G.First{G.Name{36n}}, G.Binary{S.SignedGe32{}, G.Name{30n}, G.Integer{0n}}}

def scan_move() -> G.Expr:
  G.Let{30n, G.First{G.Name{36n}},
    G.Let{31n, G.First{G.Second{G.Name{36n}}},
    G.Let{32n, G.First{G.Second{G.Second{G.Name{36n}}}},
    G.Let{33n, G.Second{G.Second{G.Second{G.Name{36n}}}},
    G.Let{34n,
    G.Let{34n, G.Widen32{G.Name{30n}}, G.Second{G.Pair{G.Index{G.Member{0n, 4n}, G.Name{34n}}, G.Name{34n}}}},
    G.Let{30n, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{34n}, G.Integer{6n}}}, G.If{G.Binary{S.Ne{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{34n}, G.Integer{1n}}}, G.NamedPower{9n, 19n}}, G.Integer{0n}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}},
    G.Let{35n,
    G.Let{35n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{34n}, G.Integer{10n}}}}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{35n}}, G.Name{35n}}}}, G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{0n}}}, G.Constant{2n, 7n}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{1n}}}, G.Name{1n}}}, G.Binary{S.SignedGt{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{11n}}}, G.Integer{0n}}}, G.Binary{S.SignedLt{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{13n}}}, G.Integer{0n}}}, G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{5n}}}, G.Constant{12n, 2n}}, G.Integer{0n}}},
    G.Let{31n, G.Boolean{True{}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{0n}}}, G.Constant{3n, 5n}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{9n}}}, G.Constant{6n, 1n}}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{1n}}}, G.Constant{13n, 6n}}}, G.Binary{S.SignedLt32{}, G.Name{30n}, G.Integer{0n}}},
    G.Let{32n, G.Boolean{True{}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}}}, G.If{G.Binary{S.Or{}, G.Binary{S.And{}, G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{0n}}}, G.Constant{1n, 3n}}, G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{0n}}}, G.Constant{14n, 2n}}}, G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{35n}, G.Integer{10n}}}, G.Integer{0n}}},
    G.Let{33n, G.Boolean{False{}}, G.Pair{G.Boolean{False{}}, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{30n}, G.Pair{G.Name{31n}, G.Pair{G.Name{32n}, G.Name{33n}}}}}}}}}}}}}}}}

def finish() -> G.Expr:
  G.Let{30n, G.First{G.Name{36n}},
    G.Let{31n, G.First{G.Second{G.Name{36n}}},
    G.Let{32n, G.First{G.Second{G.Second{G.Name{36n}}}},
    G.Let{33n, G.Second{G.Second{G.Second{G.Name{36n}}}}, G.Binary{S.And{}, G.Binary{S.And{}, G.Name{33n}, G.Name{31n}}, G.Name{32n}}}}}}

def stop() -> G.Expr:
  G.Not{G.First{scan_move()}}

def scan_step() -> G.Expr:
  G.Second{scan_move()}

def found() -> G.Expr:
  G.Let{tmp(),scan_step(),finish()}
