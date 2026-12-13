import Base

# Some is an exact result. None marks a computation outside the model.
# Inputs are the unsigned magnitudes of machine words. Use mathematical
# subtraction only when it is exact, regardless of the backend's wrap mode.
def exact(ok: Bool, value: Nat) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Some{value}
    case False{}:
      None{}

def sub(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{+x} Some{+y}:
      exact(Nat.is_le(y, x), Nat.sub(x, y))
    case _ _:
      None{}

def le(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Bool>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.is_le(x, y)}
    case _ _:
      None{}

# The right operand cannot affect the result if Goose skips it.
def and(a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match a:
    case None{}:
      None{}
    case Some{False{}}:
      Some{False{}}
    case Some{True{}}:
      b

def lt(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Bool>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.is_lt(x, y)}
    case _ _:
      None{}

def eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Bool>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.is_eq(x, y)}
    case _ _:
      None{}

def not(a: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match a:
    case Some{x}:
      Some{Bool.not(x)}
    case None{}:
      None{}

def or(a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match a:
    case None{}:
      None{}
    case Some{False{}}:
      b
    case Some{True{}}:
      Some{True{}}

def choose(c: Maybe<&2, Bool>, a: Maybe<&2, Bool>, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match c:
    case None{}:
      None{}
    case Some{False{}}:
      b
    case Some{True{}}:
      a

# Goose evaluates a let even when its value is not used in the return.
def seq(-A: Data, v: Maybe<&2, A>, rest: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match v:
    case None{}:
      None{}
    case Some{x}:
      rest
