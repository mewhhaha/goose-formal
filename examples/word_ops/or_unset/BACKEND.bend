import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Bits.bend as B

# The optimized body tests the opposite condition and swaps the exits.
def swap(+b: Bool,+x: S.Value,+y: S.Value) ->
  {S.choose(S.bit(Bool.not(b)),x,y) == S.choose(S.bit(b),y,x) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def Target.execution(x,m):
  +x = x
  swap(Nat.is_eq(x,7n),S.word(x),S.Good{S.Flags{B.ones(32n)}})
