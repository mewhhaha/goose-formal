import Base
import ./Lifetime.bend as O
import ./Semantics.bend as S
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Target.bend as Target

def Target.execution(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2, old, incoming, m):
  Q.resumed(O.test(L.rules(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2)),
    LT{},0n,Q.Negate{},S.Modulo{m})
