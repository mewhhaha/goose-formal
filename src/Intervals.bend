import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# The remaining disjuncts after the interval are equality tests on
# smaller constants. They all reduce to false in the unbounded case.
def follow(n: Nat, v: S.Value, +p: S.Policy) -> S.Value:
  match n:
    case 0n:
      v
    case 1n+i:
      S.binary(S.Or{}, p, follow(i, v, p), S.bit(False{}))

def last(+b: Bool, p: S.Policy) ->
  {S.binary(S.Or{}, p, S.bit(b), S.bit(False{})) == S.bit(b) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def unchanged(n: Nat, +b: Bool, +p: S.Policy) ->
  {follow(n, S.bit(b), p) == S.bit(b) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %Equal.sym(S.Value, follow(i, S.bit(b), p), S.bit(b), unchanged(i, b, p)) :
        {S.binary(S.Or{}, p, _, S.bit(False{})) == S.bit(b) : S.Value}
      last(b, p)

def within(a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(a), S.bit(b), S.bit(False{}))

# The Wasm branch encodes the interval as two nested ifs. The source
# uses a short-circuited && followed by zero or more || operations.
def branches(n: Nat, +a: Bool, +b: Bool, p: S.Policy) ->
  {S.choose(S.bit(a), S.choose(S.bit(b), S.bit(True{}), S.bit(False{})), S.bit(False{})) ==
    follow(n, within(a, b), p) : S.Value}:
  match a b:
    case True{} True{}:
      Equal.sym(S.Value, follow(n, S.bit(True{}), p), S.bit(True{}), unchanged(n, True{}, p))
    case True{} False{}:
      Equal.sym(S.Value, follow(n, S.bit(False{}), p), S.bit(False{}), unchanged(n, False{}, p))
    case False{} _:
      Equal.sym(S.Value, follow(n, S.bit(False{}), p), S.bit(False{}), unchanged(n, False{}, p))

def lower(sign: Bool, v: Nat, lo: Nat) -> Bool:
  Cmp.is_ge(Z.order(sign, False{}, v, lo))

def upper(sign: Bool, v: Nat, hi: Nat) -> Bool:
  Cmp.is_le(Z.order(sign, False{}, v, hi))

# Above every literal (in unsigned bits), a negative input fails the
# lower bound and a nonnegative input fails the upper bound.
def outside(n: Nat, +sign: Bool, +v: Nat, lo: Nat, hi: Nat,
  a: {Nat.cmp(v, lo) == GT{} : Cmp}, b: {Nat.cmp(v, hi) == GT{} : Cmp}) ->
  {S.predicate(follow(n, within(lower(sign, v, lo), upper(sign, v, hi)), S.Exact{})) ==
    Some{False{}} : Maybe<&2, Bool>}:
  match sign:
    case True{}:
      %Equal.sym(S.Value, follow(n, S.bit(False{}), S.Exact{}), S.bit(False{}), unchanged(n, False{}, S.Exact{})) :
        {S.predicate(_) == Some{False{}} : Maybe<&2, Bool>}
      {==}
    case False{}:
      %Equal.sym(Cmp, Nat.cmp(v, lo), GT{}, a) :
        {S.predicate(follow(n, within(Cmp.is_ge(_), Cmp.is_le(Nat.cmp(v, hi))), S.Exact{})) ==
          Some{False{}} : Maybe<&2, Bool>}
      %Equal.sym(Cmp, Nat.cmp(v, hi), GT{}, b) :
        {S.predicate(follow(n, S.bit(Cmp.is_le(_)), S.Exact{})) == Some{False{}} : Maybe<&2, Bool>}
      %Equal.sym(S.Value, follow(n, S.bit(False{}), S.Exact{}), S.bit(False{}), unchanged(n, False{}, S.Exact{})) :
        {S.predicate(_) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def above(n: Nat, +v: Nat, lo: Nat, hi: Nat,
  a: {Nat.cmp(v, lo) == GT{} : Cmp}, b: {Nat.cmp(v, hi) == GT{} : Cmp}) ->
  {S.predicate(follow(n, within(lower(Z.high(63n, v), v, lo), upper(Z.high(63n, v), v, hi)), S.Exact{})) ==
    Some{False{}} : Maybe<&2, Bool>}:
  outside(n, Z.high(63n, v), v, lo, hi, a, b)

def agree(n: Nat, +v: Nat, lo: Nat, hi: Nat, m: Nat) ->
  {S.choose(S.bit(lower(Z.high(63n, v), v, lo)),
    S.choose(S.bit(upper(Z.high(63n, v), v, hi)), S.bit(True{}), S.bit(False{})), S.bit(False{})) ==
    follow(n, within(lower(Z.high(63n, v), v, lo), upper(Z.high(63n, v), v, hi)), S.Modulo{m}) : S.Value}:
  branches(n, lower(Z.high(63n, v), v, lo), upper(Z.high(63n, v), v, hi), S.Modulo{m})
