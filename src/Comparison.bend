import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# Token numbers in the pinned compiler's model.goose. Same and
# Different mean equality and inequality of resolved identities.
type Test is Data:
  EqualTo{}
  UnequalTo{}
  Less{}
  Greater{}
  AtMost{}
  AtLeast{}
  Same{}
  Different{}

def token(test: Test) -> Nat:
  match test:
    case EqualTo{}:
      37n
    case UnequalTo{}:
      38n
    case Less{}:
      39n
    case Greater{}:
      40n
    case AtMost{}:
      41n
    case AtLeast{}:
      42n
    case Same{}:
      19n
    case Different{}:
      20n

def holds(test: Test, order: Cmp) -> Bool:
  match test:
    case EqualTo{}:
      Cmp.is_eq(order)
    case UnequalTo{}:
      Bool.not(Cmp.is_eq(order))
    case Less{}:
      Cmp.is_lt(order)
    case Greater{}:
      Cmp.is_gt(order)
    case AtMost{}:
      Cmp.is_le(order)
    case AtLeast{}:
      Cmp.is_ge(order)
    case Same{}:
      Cmp.is_eq(order)
    case Different{}:
      Bool.not(Cmp.is_eq(order))

def evaluate(code: S.Value, order: Cmp) -> S.Value:
  match code:
    case S.Good{S.Word{19n}}:
      S.bit(holds(Same{}, order))
    case S.Good{S.Word{20n}}:
      S.bit(holds(Different{}, order))
    case S.Good{S.Word{37n}}:
      S.bit(holds(EqualTo{}, order))
    case S.Good{S.Word{38n}}:
      S.bit(holds(UnequalTo{}, order))
    case S.Good{S.Word{39n}}:
      S.bit(holds(Less{}, order))
    case S.Good{S.Word{40n}}:
      S.bit(holds(Greater{}, order))
    case S.Good{S.Word{41n}}:
      S.bit(holds(AtMost{}, order))
    case S.Good{S.Word{42n}}:
      S.bit(holds(AtLeast{}, order))
    case _:
      S.Fault{}

def reverse(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

law swap_unsigned:
  for a: Nat
  for b: Nat
  {Nat.cmp(b, a) == reverse(Nat.cmp(a, b)) : Cmp}

def swap_unsigned(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      swap_unsigned(x, y)

def signs(x: Bool, y: Bool, a: Nat, b: Nat) ->
  {Z.order(y, x, b, a) == reverse(Z.order(x, y, a, b)) : Cmp}:
  match x y:
    case False{} False{}:
      swap_unsigned(a, b)
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      swap_unsigned(a, b)

law swap_signed:
  for +a: Nat
  for +b: Nat
  {Z.compare(b, a) == reverse(Z.compare(a, b)) : Cmp}

def swap_signed(a, b):
  signs(Z.high(63n, a), Z.high(63n, b), a, b)
