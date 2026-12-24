import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# The code of cc_relative_fields under its own slot numbers. A caller proves that
# its captured copy is this code under other names, so that the shared
# lemmas never have to rename anything.
def get() -> G.Expr:
  G.Block{G.If{G.Binary{S.Ne{}, G.Column{G.Member{4n, 5n}, G.Pair{G.Name{5n}, G.Integer{24n}}}, G.Cast32{G.Name{5n}}}, G.Block{G.Return{G.Integer{0n}}},
    G.Return{G.Binary{S.BitAnd{32n}, G.Shr{G.Column{G.Member{4n, 5n}, G.Pair{G.Name{5n}, G.Integer{25n}}}, G.Narrow{5n, G.Name{6n}}}, G.Integer{3n}}}}}

def kind() -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{13n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{13n}, G.Length{G.Member{12n, 5n}}}}, G.Block{G.Return{G.Constant{8n, 0n}}},
    G.Return{G.Column{G.Member{12n, 5n}, G.Pair{G.Name{13n}, G.Integer{0n}}}}}}

def gate() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{10n}, G.Integer{0n}}

def step() -> G.Expr:
  G.Let{11n, G.Let{11n, G.Name{10n}, G.Second{G.Pair{G.Index{G.Member{0n, 4n}, G.Name{11n}}, G.Name{11n}}}}, G.Let{14n, G.Share{G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{11n}, G.Integer{1n}}}, G.NamedPower{7n, 19n}}, G.Integer{0n}}, G.Not{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{6n, 13n}}, G.Binary{S.Eq{}, G.Call{2n, G.Let{12n, G.Name{0n}, G.Let{13n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{11n}, G.Integer{10n}}}}, kind()}}}, G.Constant{0n, 7n}}}}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{11n}, G.Integer{10n}}}}, G.Let{2n, G.Name{2n}, G.Recur{}}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}}, G.Let{0n, G.Second{G.Name{14n}}, G.Let{15n, G.First{G.Name{14n}}, G.Pair{G.Pair{G.Name{15n}, G.Name{0n}}, G.If{G.Name{15n}, G.Name{10n}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{11n}, G.Integer{6n}}}}}}}}}}

def fold() -> G.Expr:
  G.ShortFold{0n, 10n, 15n, 16n, gate(), step()}

def claim() -> G.Expr:
  G.Block{G.If{G.Binary{S.Ne{}, G.Column{G.Member{27n, 5n}, G.Pair{G.Name{28n}, G.Integer{24n}}}, G.Cast32{G.Name{28n}}}, G.Let{27n, G.Update{27n, 5n, G.Revise{G.Member{27n, 5n}, G.Pair{G.Name{28n}, G.Pair{G.Integer{24n}, G.Cast32{G.Name{28n}}}}}}, G.Update{27n, 5n, G.Revise{G.Member{27n, 5n}, G.Pair{G.Name{28n}, G.Pair{G.Integer{25n}, G.Integer{0n}}}}}}, G.Name{27n}}}

def mark() -> G.Expr:
  G.Block{G.Let{23n, G.Call{5n, G.Let{27n, G.Name{23n}, G.Let{28n, G.Name{24n}, claim()}}},
    G.Update{23n, 5n, G.Revise{G.Member{23n, 5n}, G.Pair{G.Name{24n}, G.Pair{G.Integer{25n}, G.Binary{S.BitOr{32n}, G.Binary{S.BitAnd{32n}, G.Column{G.Member{23n, 5n}, G.Pair{G.Name{24n}, G.Integer{25n}}}, G.Binary{S.BitXor{32n}, G.Binary{S.ShiftLeft{32n}, G.Integer{3n}, G.Narrow{5n, G.Name{25n}}}, G.Literal32{Con{127n, Con{127n, Con{127n, Con{127n, Con{15n, Nil{}}}}}}}}}, G.Binary{S.ShiftLeft{32n}, G.Name{26n}, G.Narrow{5n, G.Name{25n}}}}}}}}}}

def set() -> G.Expr:
  G.Block{G.Call{4n, G.Let{23n, G.Name{19n}, G.Let{24n, G.Name{20n}, G.Let{25n, G.Name{21n}, G.Let{26n, G.If{G.Name{22n}, G.Block{G.Integer{2n}}, G.Block{G.Integer{1n}}}, mark()}}}}}}

def region_of(fields: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{3n, G.Integer{8n},
    G.Let{3n, G.If{G.Name{2n}, G.Integer{10n}, G.Name{3n}},
    G.Let{7n, G.Call{1n, G.Let{4n, G.Name{0n}, G.Let{5n, G.Name{1n}, G.Let{6n, G.Name{3n}, get()}}}},
    G.If{G.Binary{S.Ne{}, G.Name{7n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{8n, G.Let{8n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{8n}}, G.Name{8n}}}},
    G.Let{9n, G.Boolean{False{}},
    G.Let{18n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{0n, 7n}}, G.Pair{G.Binary{S.And{}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{11n}}}, G.Integer{0n}}, G.Binary{S.Or{}, G.Not{G.Name{2n}}, G.Binary{S.SignedLt{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{13n}}}, G.Integer{0n}}}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{1n, 5n}}, G.If{G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{9n}}}, G.Constant{2n, 0n}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{9n}}}, G.Constant{3n, 2n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{2n}}}, G.Integer{0n}}}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{1n}}}, G.Let{2n, G.Name{2n}, G.Recur{}}}}}, G.Pair{G.Name{9n}, G.Name{0n}}}, G.Block{G.Let{10n, G.Boundary{True{}, 0n},
    G.Let{10n, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{4n, 8n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{6n, 13n}}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{4n}}}, G.Name{10n}}}},
    G.Let{17n, G.Share{G.Let{15n, G.Boolean{False{}}, G.Let{16n, G.Share{fields}, G.Pair{G.If{G.First{G.Name{16n}}, G.Boolean{True{}}, G.Name{9n}}, G.Second{G.Name{16n}}}}}},
    G.Let{0n, G.Second{G.Name{17n}},
    G.Let{9n, G.First{G.Name{17n}},
    G.Pair{G.Name{9n}, G.Name{0n}}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{18n}},
    G.Let{9n, G.First{G.Name{18n}},
    G.Let{0n, G.Call{3n, G.Let{19n, G.Name{0n}, G.Let{20n, G.Name{1n}, G.Let{21n, G.Name{3n}, G.Let{22n, G.Name{9n}, set()}}}}},
    G.Return{G.Pair{G.Name{9n}, G.Name{0n}}}}}}}}}}}}}}

def region() -> G.Expr:
  region_of(fold())
