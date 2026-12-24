import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# The code of cc_fixed_storage under its own slot numbers. A caller proves that
# its captured copy is this code under other names, so that the shared
# lemmas never have to rename anything.
def get() -> G.Expr:
  G.Block{G.If{G.Binary{S.Ne{}, G.Column{G.Member{2n, 5n}, G.Pair{G.Name{3n}, G.Integer{24n}}}, G.Cast32{G.Name{3n}}}, G.Block{G.Return{G.Integer{0n}}},
    G.Return{G.Binary{S.BitAnd{32n}, G.Shr{G.Column{G.Member{2n, 5n}, G.Pair{G.Name{3n}, G.Integer{25n}}}, G.Narrow{5n, G.Name{4n}}}, G.Integer{3n}}}}}

def gate() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{8n}, G.Integer{0n}}

def step() -> G.Expr:
  G.Let{9n, G.Let{9n, G.Name{8n}, G.Second{G.Pair{G.Index{G.Member{0n, 4n}, G.Name{9n}}, G.Name{9n}}}}, G.Let{11n, G.Share{G.If{G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{9n}, G.Integer{1n}}}, G.NamedPower{9n, 19n}}, G.Integer{0n}}, G.Let{10n, G.Share{G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{9n}, G.Integer{10n}}}}, G.Recur{}}}}}, G.Let{0n, G.Second{G.Name{10n}}, G.Pair{G.Not{G.First{G.Name{10n}}}, G.Name{0n}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}}, G.Let{0n, G.Second{G.Name{11n}}, G.Let{12n, G.First{G.Name{11n}}, G.Pair{G.Pair{G.Name{12n}, G.Name{0n}}, G.If{G.Name{12n}, G.Name{8n}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{9n}, G.Integer{6n}}}}}}}}}}

def fold() -> G.Expr:
  G.ShortFold{0n, 8n, 12n, 13n, gate(), step()}

def claim() -> G.Expr:
  G.Block{G.If{G.Binary{S.Ne{}, G.Column{G.Member{24n, 5n}, G.Pair{G.Name{25n}, G.Integer{24n}}}, G.Cast32{G.Name{25n}}}, G.Let{24n, G.Update{24n, 5n, G.Revise{G.Member{24n, 5n}, G.Pair{G.Name{25n}, G.Pair{G.Integer{24n}, G.Cast32{G.Name{25n}}}}}}, G.Update{24n, 5n, G.Revise{G.Member{24n, 5n}, G.Pair{G.Name{25n}, G.Pair{G.Integer{25n}, G.Integer{0n}}}}}}, G.Name{24n}}}

def mark() -> G.Expr:
  G.Block{G.Let{20n, G.Call{4n, G.Let{24n, G.Name{20n}, G.Let{25n, G.Name{21n}, claim()}}},
    G.Update{20n, 5n, G.Revise{G.Member{20n, 5n}, G.Pair{G.Name{21n}, G.Pair{G.Integer{25n}, G.Binary{S.BitOr{32n}, G.Binary{S.BitAnd{32n}, G.Column{G.Member{20n, 5n}, G.Pair{G.Name{21n}, G.Integer{25n}}}, G.Binary{S.BitXor{32n}, G.Binary{S.ShiftLeft{32n}, G.Integer{3n}, G.Narrow{5n, G.Name{22n}}}, G.Literal32{Con{127n, Con{127n, Con{127n, Con{127n, Con{15n, Nil{}}}}}}}}}, G.Binary{S.ShiftLeft{32n}, G.Name{23n}, G.Narrow{5n, G.Name{22n}}}}}}}}}}

def set() -> G.Expr:
  G.Block{G.Call{3n, G.Let{20n, G.Name{16n}, G.Let{21n, G.Name{17n}, G.Let{22n, G.Name{18n}, G.Let{23n, G.If{G.Name{19n}, G.Block{G.Integer{2n}}, G.Block{G.Integer{1n}}}, mark()}}}}}}

def region_of(fields: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{True{}}, G.Name{0n}}}},
    G.Let{5n, G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Name{1n}, G.Let{4n, G.Integer{12n}, get()}}}},
    G.If{G.Binary{S.Ne{}, G.Name{5n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{5n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{6n, G.Let{6n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{6n}}, G.Name{6n}}}},
    G.Let{7n, G.Boolean{True{}},
    G.Let{15n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{0n, 3n}}, G.Pair{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{10n}}}, G.Integer{0n}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{1n, 7n}}, G.Pair{G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{11n}}}, G.Integer{0n}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{2n, 5n}}, G.If{G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{9n}}}, G.Constant{3n, 0n}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{9n}}}, G.Constant{4n, 2n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{2n}}}, G.Integer{0n}}}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Recur{}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.Ne{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{5n}}}, G.NamedPower{6n, 31n}}, G.Integer{0n}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}, G.Block{G.Let{8n, G.Boundary{True{}, 0n},
    G.Let{8n, G.If{G.Binary{S.And{}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{7n, 8n}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{5n, 9n}}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{8n, 13n}}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{4n}}}, G.Name{8n}}},
    G.Let{14n, G.Share{G.Let{12n, G.Boolean{False{}}, G.Let{13n, G.Share{fields}, G.Pair{G.If{G.First{G.Name{13n}}, G.Boolean{False{}}, G.Name{7n}}, G.Second{G.Name{13n}}}}}},
    G.Let{0n, G.Second{G.Name{14n}},
    G.Let{7n, G.First{G.Name{14n}},
    G.Pair{G.Name{7n}, G.Name{0n}}}}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{15n}},
    G.Let{7n, G.First{G.Name{15n}},
    G.Let{0n, G.Call{2n, G.Let{16n, G.Name{0n}, G.Let{17n, G.Name{1n}, G.Let{18n, G.Integer{12n}, G.Let{19n, G.Name{7n}, set()}}}}},
    G.Return{G.Pair{G.Name{7n}, G.Name{0n}}}}}}}}}}}}

def region() -> G.Expr:
  region_of(fold())
