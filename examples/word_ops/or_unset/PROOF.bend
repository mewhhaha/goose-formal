import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Refine.bend as R
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.unset(x): {==}

def either(b: Bool,+x: Nat) ->
  R.Defined(S.choose(S.bit(b),S.Good{S.Flags{B.ones(32n)}},S.word(x))):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

def Safety.total(x):
  +x = x
  R.value_result(Model.run(x),either(Nat.is_eq(x,7n),x))
