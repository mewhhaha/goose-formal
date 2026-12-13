import Base

# Some is an exact result. None marks a computation outside the model.
# Inputs are the unsigned magnitudes of machine words. Use mathematical
# subtraction only when it is exact, regardless of the backend's wrap mode.
def exact(ok: Bool, value: Nat) -> Maybe<Nat>:
  match ok:
    case True{}:
      Some{value}
    case False{}:
      None{}

def sub(a: Maybe<Nat>, b: Maybe<Nat>) -> Maybe<Nat>:
  match a b:
    case Some{+x} Some{+y}:
      exact(Nat.is_le(y, x), Nat.sub(x, y))
    case _ _:
      None{}

def le(a: Maybe<Nat>, b: Maybe<Nat>) -> Maybe<Bool>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.is_le(x, y)}
    case _ _:
      None{}

# The right operand cannot affect the result if Goose skips it.
def and(a: Maybe<Bool>, b: Maybe<Bool>) -> Maybe<Bool>:
  match a:
    case None{}:
      None{}
    case Some{False{}}:
      Some{False{}}
    case Some{True{}}:
      b
