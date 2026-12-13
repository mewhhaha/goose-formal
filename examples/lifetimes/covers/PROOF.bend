import Base
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.covers(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2):
  Q.negative_decision(L.test(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2))

def Safety.total(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2):
  +src = src
  +target = target
  +bound = bound
  +part = part
  +exact = exact
  +slot = slot
  +view = view
  +src2 = src2
  +target2 = target2
  +bound2 = bound2
  +part2 = part2
  +exact2 = exact2
  +slot2 = slot2
  +view2 = view2
  (Bool.not(Q.matches(L.test(src, target, bound, part, exact, slot, view, src2, target2, bound2, part2, exact2, slot2, view2))),
    L.covers(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2))
