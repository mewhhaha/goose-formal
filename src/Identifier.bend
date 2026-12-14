import Base
import ./Semantics.bend as S
import ./Sequence.bend as Q

def between(+x: Nat, lo: Nat, hi: Nat) -> Bool:
  Bool.and(Nat.is_ge(x,lo),Nat.is_le(x,hi))

def digit(x: Nat) -> Bool:
  between(x,48n,57n)

def allowed(u: Bool, d: Bool, a: Bool, b: Bool) -> Bool:
  Bool.or(u,Bool.or(d,Bool.or(a,b)))

def part(+x: Nat) -> Bool:
  allowed(Nat.is_eq(x,95n),digit(x),between(x,65n,90n),between(x,97n,122n))

def all(xs: List<&2,Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> tail:
      Bool.and(part(x),all(tail))

# This is the lexical test. Keywords are a separate compiler query.
def name(xs: List<&2,Nat>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case +x <> tail:
      Bool.and(Bool.not(digit(x)),all(x <> tail))

def range(+value: S.Value, lo: Nat, hi: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Ge{},S.Exact{},value,S.word(lo)),
                            S.binary(S.Le{},S.Exact{},value,S.word(hi)))

def reject(u: S.Value, d: S.Value, a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},
    S.binary(S.And{},S.Exact{},
      S.binary(S.And{},S.Exact{},u,S.invert(d)),S.invert(a)),S.invert(b))

def invalid(+value: S.Value) -> S.Value:
  reject(S.binary(S.Ne{},S.Exact{},value,S.word(95n)),range(value,48n,57n),
         range(value,65n,90n),range(value,97n,122n))

def de_morgan(u: Bool, d: Bool, a: Bool, b: Bool) ->
  {reject(S.bit(Bool.not(u)),S.bit(d),S.bit(a),S.bit(b)) ==
   S.bit(Bool.not(allowed(u,d,a,b))) : S.Value}:
  match u d a b:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def within(+x: Nat, +lo: Nat, +hi: Nat) ->
  {range(S.word(x),lo,hi) == S.bit(between(x,lo,hi)) : S.Value}:
  Q.proceed(Nat.is_ge(x,lo),Nat.is_le(x,hi))

def tested(+x: Nat) -> {invalid(S.word(x)) == S.bit(Bool.not(part(x))) : S.Value}:
  +u = S.bit(Nat.is_ne(x,95n))
  +d = range(S.word(x),48n,57n)
  +a = range(S.word(x),65n,90n)
  +b = range(S.word(x),97n,122n)
  +goal = S.bit(Bool.not(part(x)))
  %Equal.sym(S.Value,d,S.bit(digit(x)),within(x,48n,57n)) :
    {reject(u,_,a,b) == goal : S.Value}
  %Equal.sym(S.Value,a,S.bit(between(x,65n,90n)),within(x,65n,90n)) :
    {reject(u,S.bit(digit(x)),_,b) == goal : S.Value}
  %Equal.sym(S.Value,b,S.bit(between(x,97n,122n)),within(x,97n,122n)) :
    {reject(u,S.bit(digit(x)),S.bit(between(x,65n,90n)),_) == goal : S.Value}
  de_morgan(Nat.is_eq(x,95n),digit(x),between(x,65n,90n),between(x,97n,122n))

def first(+d: Bool, +rest: Bool) ->
  {S.choose(S.bit(d),S.bit(False{}),S.bit(rest)) == S.bit(Bool.and(Bool.not(d),rest)) : S.Value}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}
