import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T

# Compiled code tests the opposite condition and swaps the two arms.
def arms(same: Bool,sign: Cmp,+k: S.Value,+body: S.Value,+fresh: S.Value) ->
  {S.choose(S.bit(Bool.not(same)),S.choose(S.bit(Cmp.is_lt(sign)),fresh,body),k) ==
   S.choose(S.bit(same),k,S.choose(S.bit(Cmp.is_ge(sign)),body,fresh)) : S.Value}:
  match same sign:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def term(+p0: Nat,+p1: Nat,+p2: Nat,+m: Nat,e: G.Expr) -> S.Value:
  G.eval(e,C.inputs(p0,p1,p2),S.Modulo{m})

def body() -> G.Expr:
  G.Cast32{G.Compute{S.Plus{},False{},G.Name{1n},G.Widen32{G.Name{0n}}}}

def fresh() -> G.Expr:
  G.Cast32{G.Compute{S.Plus{},False{},G.Name{2n},
    G.Widen32{G.Compute32{S.Minus{},G.Compute32{S.Minus{},G.Integer{0n},G.Name{0n}},G.Integer{2n}}}}}

def none() -> List<&2,Nat>:
  [127n,127n,127n,127n,15n]

def T.execution(p0,p1,p2,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +m = m
  arms(B.matches(B.expand(none(),32n),p0),Z.compare32(p0,0n),
    term(p0,p1,p2,m,G.Literal32{none()}),term(p0,p1,p2,m,body()),term(p0,p1,p2,m,fresh()))
