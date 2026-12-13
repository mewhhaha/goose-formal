import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Semantics.bend as S
import ./Model.bend as Model

def lower(a: Nat, b: Nat) -> {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      lower(x, y)

def upper(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Nat.is_lt(a, 1n+b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n 0n:
      {==}
    case 2n+x 0n:
      {==}
    case 1n+x 1n+y:
      upper(x, y)

def both(a: Bool, b: Bool) ->
  {S.predicate(S.logic(S.And{}, a, S.bit(b))) == Some{Bool.and(a, b)} : Maybe<&2, Bool>}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def Laws.decimal_digit(c):
  %lower(c, 48n) : {Model.run(c) == Some{Bool.and(_, Nat.is_lt(c, 58n))} : Maybe<&2, Bool>}
  %upper(c, 57n) : {Model.run(c) == Some{Bool.and(Nat.is_ge(c, 48n), _)} : Maybe<&2, Bool>}
  both(Nat.is_ge(c, 48n), Nat.is_le(c, 57n))

def Safety.total(c):
  (Bool.and(Nat.is_le(48n, c), Nat.is_lt(c, 58n)), Laws.decimal_digit(c))
