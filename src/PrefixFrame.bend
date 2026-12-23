import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./PrefixCache.bend as K
import ./Semantics.bend as S

# One query and one field visit. The size query, the image query and
# the recursive positions stay open. The memo shift is a parameter,
# so aligning the two sides never expands a memo mask.
def region(+check: Bool,+k: Nat,+size: G.Expr,fields: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{5n, G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Name{1n}, G.Let{4n, G.Integer{k}, K.guard(check,1n,T.body1())}}}},
    G.If{G.Binary{S.Ne{}, G.Name{5n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{5n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{6n, G.Boolean{False{}},
    G.Let{57n, G.Share{G.Let{29n, G.Share{G.Let{28n, G.Share{G.Let{27n, G.Share{G.Call{2n, G.Let{7n, G.Name{0n}, G.Let{8n, G.Name{1n}, size}}}}, G.Let{0n, G.Second{G.Name{27n}}, G.Pair{G.Binary{S.Eq{}, G.First{G.Name{27n}}, G.Integer{2n}}, G.Name{0n}}}}}, G.Let{0n, G.Second{G.Name{28n}}, G.If{G.First{G.Name{28n}}, G.Pair{G.Not{G.Call{3n, G.Let{17n, G.Name{0n}, G.Let{18n, G.Name{1n}, K.guard(check,3n,T.body3())}}}}, G.Name{0n}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}}}}, G.Let{0n, G.Second{G.Name{29n}}, G.If{G.First{G.Name{29n}}, G.Block{G.Let{30n, G.Let{30n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{30n}}, G.Name{30n}}}},
    G.Let{56n, G.Share{G.If{G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{30n}, G.Integer{0n}}}, G.Constant{8n, 8n}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{30n}, G.Integer{0n}}}, G.Constant{6n, 9n}}}, G.Block{G.Let{31n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{30n}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{55n, G.Share{G.Let{53n, G.Boolean{False{}}, G.Let{54n, G.Share{fields}, G.Pair{G.If{G.First{G.Name{54n}}, G.Boolean{True{}}, G.Name{6n}}, G.Second{G.Name{54n}}}}}},
    G.Let{0n, G.Second{G.Name{55n}},
    G.Let{6n, G.First{G.Name{55n}},
    G.Pair{G.Name{6n}, G.Name{0n}}}}}}}, G.Pair{G.Name{6n}, G.Name{0n}}}},
    G.Let{0n, G.Second{G.Name{56n}},
    G.Let{6n, G.First{G.Name{56n}},
    G.Pair{G.Name{6n}, G.Name{0n}}}}}}}, G.Pair{G.Name{6n}, G.Name{0n}}}}}},
    G.Let{0n, G.Second{G.Name{57n}},
    G.Let{6n, G.First{G.Name{57n}},
    G.Let{0n, G.Call{9n, G.Let{58n, G.Name{0n}, G.Let{59n, G.Name{1n}, G.Let{60n, G.Integer{k}, G.Let{61n, G.Name{6n}, K.guard(check,9n,T.body9())}}}}},
    G.Return{G.Pair{G.Name{6n}, G.Name{0n}}}}}}}}}}}

def step(+size: G.Expr,+image: G.Expr,child: G.Expr) -> G.Expr:
  G.Let{32n, G.Let{32n, G.Widen32{G.Name{31n}}, G.Second{G.Pair{G.Index{G.Member{0n, 4n}, G.Name{32n}}, G.Name{32n}}}}, G.Let{52n, G.Share{G.If{G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{32n}, G.Integer{1n}}}, G.NamedPower{9n, 19n}}, G.Integer{0n}}, G.Let{51n, G.Share{G.Let{34n, G.Share{G.Let{33n, G.Share{G.Call{2n, G.Let{7n, G.Name{0n}, G.Let{8n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{32n}, G.Integer{10n}}}}, size}}}}, G.Let{0n, G.Second{G.Name{33n}}, G.Pair{G.Binary{S.Eq{}, G.First{G.Name{33n}}, G.Integer{1n}}, G.Name{0n}}}}}, G.Let{0n, G.Second{G.Name{34n}}, G.If{G.First{G.Name{34n}}, G.Let{50n, G.Share{G.Call{6n, G.Let{35n, G.Name{0n}, G.Let{36n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{32n}, G.Integer{10n}}}}, image}}}}, G.Let{0n, G.Second{G.Name{50n}}, G.Pair{G.Not{G.First{G.Name{50n}}}, G.Name{0n}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}}}}, G.Let{0n, G.Second{G.Name{51n}}, G.If{G.First{G.Name{51n}}, G.Pair{G.Boolean{True{}}, G.Name{0n}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{32n}, G.Integer{10n}}}}, child}}}}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}}, G.Let{0n, G.Second{G.Name{52n}}, G.Let{53n, G.First{G.Name{52n}}, G.Pair{G.Pair{G.Name{53n}, G.Name{0n}}, G.If{G.Name{53n}, G.Name{31n}, G.Column{G.Member{0n, 4n}, G.Pair{G.Name{32n}, G.Integer{6n}}}}}}}}}

def loop(n: Nat,+size: G.Expr,+image: G.Expr,child: G.Expr) -> G.Expr:
  G.short_fold(n,0n,31n,53n,54n,T.gate0(),step(size,image,child))

def visit(+size: G.Expr,+image: G.Expr,child: G.Expr,rest: G.Expr) -> G.Expr:
  +out : G.Expr = G.Pair{G.Name{53n},G.Name{0n}}
  G.If{T.gate0(),G.Let{54n,step(size,image,child),G.Let{31n,G.Second{G.Name{54n}},
    G.Let{53n,G.First{G.First{G.Name{54n}}},G.Let{0n,G.Second{G.First{G.Name{54n}}},G.If{G.Name{53n},out,rest}}}}},out}

def input(r: S.Value,i: S.Value,env: G.Env) -> G.Env:
  G.Bind{1n,i,G.Bind{0n,r,env}}
