import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# Both the concrete witness and the general traversal check the same
# expression. Select the field in the first turn and then reconstruct
# the whole short fold, including the guard, slot numbers and output.
def root(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,G.Block{x},_}: root(x)
    case G.Let{193n,G.Share{G.Second{G.Block{G.If{_,G.Let{195n,G.Share{x},_},_}}}},_}: x
    case G.Let{_,_,tail}: root(tail)
    case _: G.Abort{}

def bounds() -> G.Expr:
  G.Binary{S.SignedGe32{},G.Name{30n},G.Integer{0n}}

def cursor() -> G.Expr:
  G.Column{G.Member{0n,4n},G.Pair{G.Column{G.Member{0n,5n},G.Pair{G.Name{1n},G.Integer{3n}}},G.Integer{4n}}}

def unpack(x: G.Expr) -> G.Expr:
  G.Let{0n,G.First{G.Name{193n}},
  G.Let{30n,G.First{G.Second{G.Name{193n}}},
  G.Let{31n,G.First{G.Second{G.Second{G.Name{193n}}}},
  G.Let{32n,G.Second{G.Second{G.Second{G.Name{193n}}}},x}}}}

def output() -> G.Expr:
  unpack(G.Pair{G.Binary{S.And{},G.Name{32n},G.Name{31n}},G.Name{0n}})

def load(x: G.Expr) -> G.Expr:
  G.Let{33n,G.Let{33n,G.Widen32{G.Name{30n}},
    G.Second{G.Pair{G.Index{G.Member{0n,4n},G.Name{33n}},G.Name{33n}}}},
    G.Let{30n,G.Column{G.Member{0n,4n},G.Pair{G.Name{33n},G.Integer{6n}}},x}}

def fold(n: Nat,x: G.Expr) -> G.Expr:
  G.short_fold(n,193n,30n,194n,195n,bounds(),G.Share{x})

def body(n: Nat,x: G.Expr) -> G.Expr:
  G.Let{31n,G.Boolean{False{}},G.Let{32n,G.Boolean{True{}},
  G.Let{193n,G.Pair{G.Name{0n},G.Pair{G.Name{30n},G.Pair{G.Name{31n},G.Name{32n}}}},
  G.Let{194n,G.Boolean{False{}},
  G.Let{193n,G.Share{G.Second{G.Block{fold(n,x)}}},output()}}}}}

def block(n: Nat,x: G.Expr) -> G.Expr:
  G.Block{G.Let{30n,cursor(),body(n,x)}}
