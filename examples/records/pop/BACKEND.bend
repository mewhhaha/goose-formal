import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

# The compiled branch skips the store on depth <= 0.
def skip(+order: Cmp, +before: S.Value, +after: S.Value) ->
  {S.choose(S.bit(Cmp.is_le(order)), before, after) ==
   S.choose(S.bit(Cmp.is_gt(order)), after, before) : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Target.execution(d, record, m):
  +d = d
  skip(Z.compare(d, 0n), S.put(50n, S.word(d), S.blank()),
    S.put(50n, S.word(S.difference(64n, d, 1n)), S.blank()))
