import Base
import ./DecimalScan.bend as D
import ./Goose.bend as G
import ./Semantics.bend as S

# Where the reader runs. An inlined call uses later bindings.
type Place is Data:
  Alone{}
  Number{}
  Size{}

def base(place: Place) -> Nat:
  match place:
    case Alone{}: 0n
    case Number{}: 2n
    case Size{}: 6n

# The captured loop of a decimal reader. Its bindings are the text, the
# cursor, the starting position, the value and the digit, numbered from k.
def body(+k: Nat) -> G.Expr:
  +xs : G.Expr = G.Name{k}
  +at : G.Expr = G.Name{1n+k}
  +byte : G.Expr = G.Index{xs,at}
  +n : G.Expr = G.Name{3n+k}
  +d : G.Expr = G.Name{4n+k}
  +none : G.Expr = G.Block{G.Return{G.Pair{G.Pair{G.Integer{0n},G.Boolean{False{}}},at}}}
  G.If{G.Binary{S.And{},G.Binary{S.And{},G.Binary{S.SignedLt{},at,G.Length{xs}},
      G.Binary{S.Ge{},byte,G.Integer{48n}}},G.Binary{S.Le{},byte,G.Integer{57n}}},
    G.Let{4n+k,G.WidenUnsigned{8n,64n,G.Binary{S.WrapSub{8n},byte,G.Integer{48n}}},
      G.If{G.Binary{S.SignedGt{},n,G.Binary{S.SignedDiv{False{}},
          G.Compute{S.Minus{},False{},G.Boundary{False{},63n},d},G.Integer{10n}}},none,
        G.Let{3n+k,G.Compute{S.Plus{},False{},G.Binary{S.SignedMul{False{}},n,G.Integer{10n}},d},
          G.Let{1n+k,G.Compute{S.Plus{},False{},at,G.Integer{1n}},G.Recur{}}}}},
    G.If{G.Binary{S.Eq{},at,G.Name{2n+k}},none,G.Return{G.Pair{G.Pair{n,G.Boolean{True{}}},at}}}}

def next(+k: Nat, +e: G.Env, +p: S.Policy) -> G.Env:
  +v = G.lookup(e,1n+k)
  +d = D.digit(p,G.lookup(e,k),v)
  G.Bind{1n+k,D.moved(p,v),G.Bind{3n+k,D.grown(p,G.lookup(e,3n+k),d),G.Bind{4n+k,d,e}}}

def Raw(place: Place, +n: Nat, +e: G.Env, +p: S.Policy) -> Type:
  +k = base(place)
  {G.execute(G.descend(n,0n,body(k)),e,p) ==
    D.trip(n,p,G.lookup(e,k),G.lookup(e,2n+k),G.lookup(e,1n+k),G.lookup(e,3n+k)) : S.Value}

def turn(+k: Nat, +i: Nat, +e: G.Env, +p: S.Policy, tail: S.Value) -> S.Value:
  D.step(p,G.lookup(e,k),G.lookup(e,2n+k),G.lookup(e,1n+k),G.lookup(e,3n+k),tail)

def raw(+n: Nat, +place: Place, +e: G.Env, +p: S.Policy) -> Raw(place,n,e,p):
  match n place:
    case 0n Alone{}: {==}
    case 0n Number{}: {==}
    case 0n Size{}: {==}
    case 1n+ +i Alone{}:
      %raw(i,Alone{},next(0n,e,p),p) : {G.execute(G.descend(1n+i,0n,body(0n)),e,p) == turn(0n,i,e,p,_) : S.Value}
      {==}
    case 1n+ +i Number{}:
      %raw(i,Number{},next(2n,e,p),p) : {G.execute(G.descend(1n+i,0n,body(2n)),e,p) == turn(2n,i,e,p,_) : S.Value}
      {==}
    case 1n+ +i Size{}:
      %raw(i,Size{},next(6n,e,p),p) : {G.execute(G.descend(1n+i,0n,body(6n)),e,p) == turn(6n,i,e,p,_) : S.Value}
      {==}
