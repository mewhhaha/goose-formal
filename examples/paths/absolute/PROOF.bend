import Base
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Paths.bend as P

def Laws.absolute_prefix(data):
  match data:
    case Nil{}:
      {==}
    case a <> Nil{}:
      +a = a
      P.bit(P.condition(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), False{}, False{}), P.separator(a), P.short(a))
    case a <> b <> Nil{}:
      +a = a
      P.bit(P.condition(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), False{}, False{}), P.separator(a), P.short(a))
    case a <> b <> c <> t:
      +a = a
      +b = b
      +t = t
      P.bit(P.condition(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), P.long(t), Nat.is_eq(b, 58n)),
        P.absolute(a <> b <> c <> t),
        P.decisions(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), P.long(t), Nat.is_eq(b, 58n)))

def Safety.total(data):
  +data = data
  (P.absolute(data), Laws.absolute_prefix(data))

def Laws.syntax(data, ok):
  +data = data
  %P.rooted_valid(data, ok) :
    {Model.run(data) == Some{_} : Maybe<&2, Bool>}
  Laws.absolute_prefix(data)
