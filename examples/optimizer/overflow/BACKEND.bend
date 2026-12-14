import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Edges.bend as E
import ./Overflow.bend as O
import ./LAWS.bend as L
import ./Target.bend as Target

# Each branch skips a return on the opposite comparison.
def emitted(op: S.Math, +c: Cmp, upper: S.Value, lower: S.Value) -> S.Value:
  match op:
    case S.Plus{}:
      S.choose(S.bit(Cmp.is_le(c)),
        S.choose(S.bit(Cmp.is_ge(c)),S.bit(True{}),lower),upper)
    case S.Minus{}:
      S.choose(S.bit(Cmp.is_ge(c)),
        S.choose(S.bit(Cmp.is_le(c)),S.bit(True{}),lower),upper)

def equivalent(op: S.Math, c: Cmp, upper: S.Value, lower: S.Value) ->
  {emitted(op,c,upper,lower) == O.paths(op,c,upper,lower) : S.Value}:
  match op c:
    case S.Plus{} LT{}:
      {==}
    case S.Plus{} EQ{}:
      {==}
    case S.Plus{} GT{}:
      {==}
    case S.Minus{} LT{}:
      {==}
    case S.Minus{} EQ{}:
      {==}
    case S.Minus{} GT{}:
      {==}

def arm(+low: Bool, x: Nat, y: Nat) -> S.Value:
  z = S.bound_result(E.inverse(L.operation()),64n,low,63n,S.bits64(y))
  S.bit(E.branch(low,Z.compare(S.bits64(x),z)))

def Target.execution(x,y,m):
  +x = x
  +y = y
  equivalent(L.operation(),Z.compare(S.bits64(y),0n),arm(False{},x,y),arm(True{},x,y))
