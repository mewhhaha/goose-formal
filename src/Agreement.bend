import Base
import ./Semantics.bend as S
import ./Finite.bend as F

# Equality of two bit-valued machines by computation on a finite
# prefix, followed by a single proof for every other input.
def value(x: Maybe<&2, Bool>) -> Bool:
  match x:
    case Some{b}:
      b
    case None{}:
      False{}

def entry(x: S.Value, b: Bool, -rest: Type, ok: F.accept(S.predicate(x), b, rest)) ->
  {x == S.bit(b) : S.Value} & rest:
  match x b:
    case S.Good{S.Bit{True{}}} True{}:
      ({==}, ok)
    case S.Good{S.Bit{False{}}} False{}:
      ({==}, ok)
    case S.Good{S.Bit{True{}}} False{}:
      match ok:
    case S.Good{S.Bit{False{}}} True{}:
      match ok:
    case S.Fault{} _:
      match ok:
    case S.Good{S.Word{n}} _:
      match ok:
    case S.Good{S.Int{w, n}} _:
      match ok:
    case S.Good{S.Float{w, n}} _:
      match ok:
    case S.Good{S.Limit{sign, bits}} _:
      match ok:
    case S.Good{S.Power{bits}} _:
      match ok:
    case S.Good{S.Flags{bits}} _:
      match ok:
    case S.Good{S.Table{rows}} _:
      match ok:
    case S.Good{S.Row{cells}} _:
      match ok:
    case S.Good{S.PendingRow{cells}} _:
      match ok:
    case S.Good{S.EmptyRecord{}} _:
      match ok:
    case S.Good{S.Field{key, value, rest}} _:
      match ok:
    case S.Good{S.Buffer{start, xs}} _:
      match ok:
    case S.Good{S.View{o, n, data}} _:
      match ok:
    case S.Good{S.Pair{a, d}} _:
      match ok:

def Same(x: S.Value, +y: S.Value, rest: Type) -> Type:
  +b = value(S.predicate(y))
  F.accept(S.predicate(x), b, F.accept(S.predicate(y), b, rest))

def align(-x: S.Value, -y: S.Value, -b: Bool, -rest: Type, h: {x == S.bit(b) : S.Value},
  pair: {y == S.bit(b) : S.Value} & rest) -> {x == y : S.Value}:
  (g, _) = pair
  %Equal.sym(S.Value, y, S.bit(b), g) : {x == _ : S.Value}
  h

def align_left(-x: S.Value, y: S.Value, b: Bool, -rest: Type,
  pair: {x == S.bit(b) : S.Value} & F.accept(S.predicate(y), b, rest)) -> {x == y : S.Value}:
  (h, tail) = pair
  align(x, y, b, rest, h, entry(y, b, rest, tail))

def use(x: S.Value, +y: S.Value, -rest: Type, ok: Same(x, y, rest)) -> {x == y : S.Value}:
  +b = value(S.predicate(y))
  align_left(x, y, b, rest, entry(x, b, F.accept(S.predicate(y), b, rest), ok))

def more(x: S.Value, +y: S.Value, -rest: Type, ok: Same(x, y, rest)) -> rest:
  +b = value(S.predicate(y))
  F.more(S.predicate(y), b, rest, F.more(S.predicate(x), b, F.accept(S.predicate(y), b, rest), ok))

def Agree(~left: @+i:Nat -> @+m:Nat -> S.Value, ~right: @+i:Nat -> @+m:Nat -> S.Value,
  count: Nat, +start: Nat, +m: Nat) -> Type:
  match count:
    case 0n:
      @c:Nat -> {left(Nat.add(start, c), m) == right(Nat.add(start, c), m) : S.Value}
    case 1n+n:
      Same(left(start, m), right(start, m), Agree(~left, ~right, n, 1n+start, m))

def compare(~left: @+i:Nat -> @+m:Nat -> S.Value, ~right: @+i:Nat -> @+m:Nat -> S.Value,
  count: Nat, +start: Nat, +i: Nat, +m: Nat, ok: Agree(~left, ~right, count, start, m)) ->
  {left(Nat.add(start, i), m) == right(Nat.add(start, i), m) : S.Value}:
  match count i:
    case 0n x:
      ok(x)
    case 1n+n 0n:
      %F.zero(start) : {left(_, m) == right(_, m) : S.Value}
      use(left(start, m), right(start, m), Agree(~left, ~right, n, 1n+start, m), ok)
    case 1n+n 1n+j:
      %F.step(start, j) : {left(_, m) == right(_, m) : S.Value}
      compare(~left, ~right, n, 1n+start, j, m,
        more(left(start, m), right(start, m), Agree(~left, ~right, n, 1n+start, m), ok))
