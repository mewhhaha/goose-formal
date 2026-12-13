import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def both(+x: Bool, +y: Bool) ->
  {S.predicate(S.choose(S.bit(x),S.bit(y),S.bit(False{}))) == Some{Bool.and(x,y)} : Maybe<&2,Bool>}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.overlap(a,b,c,d):
  both(Cmp.is_lt(Z.compare(a,d)),Cmp.is_lt(Z.compare(c,b)))

def Safety.total(a,b,c,d):
  +a = a
  +b = b
  +c = c
  +d = d
  (Laws.crosses(a,b,c,d),Laws.overlap(a,b,c,d))
