import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Paths.bend as P

def Target.execution(xs, ptr, m):
  match xs:
    case Nil{}:
      {==}
    case +x <> Nil{}:
      P.guards(Nat.is_eq(x, 47n), Nat.is_eq(x, 92n), S.bit(False{}))
    case +x <> y <> Nil{}:
      P.guards(Nat.is_eq(x, 47n), Nat.is_eq(x, 92n), S.bit(False{}))
    case +x <> y <> z <> t:
      P.guards(Nat.is_eq(x, 47n), Nat.is_eq(x, 92n),
        S.choose(S.bit(P.long(t)), S.bit(Nat.is_eq(y, 58n)), S.bit(False{})))
