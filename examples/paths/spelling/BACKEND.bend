import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Paths.bend as P

def Target.execution(xs, ptr, m):
  match xs:
    case Nil{}:
      {==}
    case +a <> Nil{}:
      +x = Nat.is_eq(a, 46n)
      P.jump(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), False{}, False{},
        S.choose(S.bit(x), S.bit(True{}), S.bit(False{})), P.dot(x, S.bit(True{})),
        P.check_dot(x, S.bit(True{}), S.bit(True{}), {==}))
    case +a <> +b <> Nil{}:
      +x = Nat.is_eq(a, 46n)
      +s = Nat.is_eq(b, 47n)
      +r = Nat.is_eq(b, 92n)
      +d = Nat.is_eq(b, 46n)
      +q = S.choose(S.bit(d), S.bit(True{}), S.bit(False{}))
      P.jump(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), False{}, False{},
        S.choose(S.bit(x), P.either(s,r,q), S.bit(False{})), P.dot(x, P.condition(s,r,d,True{})),
        P.suffix(x,s,r,q))
    case +a <> +b <> +c <> t:
      +x = Nat.is_eq(a, 46n)
      +s = Nat.is_eq(b, 47n)
      +r = Nat.is_eq(b, 92n)
      +d = Nat.is_eq(b, 46n)
      +y = Nat.is_eq(c, 47n)
      +z = Nat.is_eq(c, 92n)
      +q = S.choose(S.bit(d), S.choose(S.bit(y), S.bit(True{}), S.bit(z)), S.bit(False{}))
      P.jump(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), P.long(t), Nat.is_eq(b, 58n),
        S.choose(S.bit(x), P.either(s,r,q), S.bit(False{})), P.triple(x,s,r,d,y,z),
        P.suffix(x,s,r,q))
