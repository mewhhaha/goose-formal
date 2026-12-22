import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S

# The walk updates one tuple. The stop predicate reads the same pure
# move as the two branches that extract its new local values.
def tmp() -> Nat:
  N.slot(36n)

def scan_test() -> G.Expr:
  G.Let{N.slot(30n), G.First{G.Name{N.slot(36n)}}, G.Binary{S.SignedGe32{}, G.Name{N.slot(30n)}, G.Integer{0n}}}

def scan_move() -> G.Expr:
  G.Let{N.slot(30n), G.First{G.Name{N.slot(36n)}},
    G.Let{N.slot(31n), G.First{G.Second{G.Name{N.slot(36n)}}},
    G.Let{N.slot(32n), G.First{G.Second{G.Second{G.Name{N.slot(36n)}}}},
    G.Let{N.slot(33n), G.Second{G.Second{G.Second{G.Name{N.slot(36n)}}}},
    G.Let{N.slot(34n),
    G.Let{N.slot(34n), G.Widen32{G.Name{N.slot(30n)}}, G.Second{G.Pair{G.Index{G.Member{N.slot(0n), 4n}, G.Name{N.slot(34n)}}, G.Name{N.slot(34n)}}}},
    G.Let{N.slot(30n), G.Column{G.Member{N.slot(0n), 4n}, G.Pair{G.Name{N.slot(34n)}, G.Integer{6n}}}, G.If{G.Binary{S.Ne{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{N.slot(0n), 4n}, G.Pair{G.Name{N.slot(34n)}, G.Integer{1n}}}, G.NamedPower{N.f_pad(), 19n}}, G.Integer{0n}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}},
    G.Let{N.slot(35n),
    G.Let{N.slot(35n), G.Widen32{G.Column{G.Member{N.slot(0n), 4n}, G.Pair{G.Name{N.slot(34n)}, G.Integer{10n}}}}, G.Second{G.Pair{G.Index{G.Member{N.slot(0n), 5n}, G.Name{N.slot(35n)}}, G.Name{N.slot(35n)}}}}, G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{0n}}}, G.Constant{N.ty_ref(), 7n}}, G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{1n}}}, G.Name{N.slot(1n)}}}, G.Binary{S.SignedGt{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{11n}}}, G.Integer{0n}}}, G.Binary{S.SignedLt{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{13n}}}, G.Integer{0n}}}, G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{5n}}}, G.Constant{N.tf_optional(), 2n}}, G.Integer{0n}}},
    G.Let{N.slot(31n), G.Boolean{True{}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{0n}}}, G.Constant{N.ty_array(), 5n}}, G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{9n}}}, G.Constant{N.a_var(), 1n}}}, G.Binary{S.Eq{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{1n}}}, G.Constant{N.type_u8(), 6n}}}, G.Binary{S.SignedLt32{}, G.Name{N.slot(30n)}, G.Integer{0n}}},
    G.Let{N.slot(32n), G.Boolean{True{}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}}}, G.If{G.Binary{S.Or{}, G.Binary{S.And{}, G.Binary{S.Ne{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{0n}}}, G.Constant{N.ty_int(), 3n}}, G.Binary{S.Ne{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{0n}}}, G.Constant{N.ty_bool(), 2n}}}, G.Binary{S.Ne{}, G.Column{G.Member{N.slot(0n), 5n}, G.Pair{G.Name{N.slot(35n)}, G.Integer{10n}}}, G.Integer{0n}}},
    G.Let{N.slot(33n), G.Boolean{False{}}, G.Pair{G.Boolean{False{}}, G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}}}, G.Pair{G.Boolean{True{}}, G.Pair{G.Name{N.slot(30n)}, G.Pair{G.Name{N.slot(31n)}, G.Pair{G.Name{N.slot(32n)}, G.Name{N.slot(33n)}}}}}}}}}}}}}}}}

def finish() -> G.Expr:
  G.Let{N.slot(30n), G.First{G.Name{N.slot(36n)}},
    G.Let{N.slot(31n), G.First{G.Second{G.Name{N.slot(36n)}}},
    G.Let{N.slot(32n), G.First{G.Second{G.Second{G.Name{N.slot(36n)}}}},
    G.Let{N.slot(33n), G.Second{G.Second{G.Second{G.Name{N.slot(36n)}}}}, G.Binary{S.And{}, G.Binary{S.And{}, G.Name{N.slot(33n)}, G.Name{N.slot(31n)}}, G.Name{N.slot(32n)}}}}}}

def stop() -> G.Expr:
  G.Not{G.First{scan_move()}}

def scan_step() -> G.Expr:
  G.Second{scan_move()}

def found() -> G.Expr:
  G.Let{tmp(),scan_step(),finish()}
