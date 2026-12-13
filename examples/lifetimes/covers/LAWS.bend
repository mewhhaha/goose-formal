import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# A negative old value is a wildcard for source, target or component.
def mismatch(+old: Nat, incoming: Nat) -> Q.Test:
  Q.Both{Q.Given{Cmp.is_ge(Z.compare32(old,0n))},Q.Given{Nat.is_ne(old,incoming)}}

# These are the ways an incoming alternative would force a change.
# This helper compares alternatives for an already selected root.
def test(+src: Nat, +target: Nat, +bound: Nat, +part: Nat,
    +exact: Bool, +slot: Bool, +view: Bool, +src2: Nat,
    +target2: Nat, +bound2: Nat, +part2: Nat, +exact2: Bool,
    +slot2: Bool, +view2: Bool) -> Q.Test:
  lost_exact : Q.Test = Q.Both{Q.Given{exact},Q.Given{Bool.not(exact2)}}
  lost_slot : Q.Test = Q.Both{Q.Given{slot},Q.Given{Bool.not(slot2)}}
  added_view : Q.Test = Q.Both{Q.Given{Bool.not(view)},Q.Given{view2}}
  flag : Q.Test = Q.Either{Q.Either{lost_exact,lost_slot},added_view}
  identity : Q.Test = Q.Either{Q.Either{flag,mismatch(src,src2)},mismatch(target,target2)}
  deeper : Q.Test = Q.Given{Cmp.is_lt(Z.compare32(bound,bound2))}
  Q.Either{Q.Either{identity,deeper},mismatch(part,part2)}

law covers:
  for +src: Nat
  for +target: Nat
  for +bound: Nat
  for +part: Nat
  for +exact: Bool
  for +slot: Bool
  for +view: Bool
  for +src2: Nat
  for +target2: Nat
  for +bound2: Nat
  for +part2: Nat
  for +exact2: Bool
  for +slot2: Bool
  for +view2: Bool
  {Model.run(src, target, bound, part, exact, slot, view,
    src2, target2, bound2, part2, exact2, slot2, view2) ==
    Some{Bool.not(Q.matches(test(src, target, bound, part, exact, slot, view, src2, target2, bound2, part2, exact2, slot2, view2)))} : Maybe<&2,Bool>}
