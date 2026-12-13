import Base
import ./Lifetime.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# A negative old value is a wildcard for source, target or component.
def mismatch(+old: Nat, incoming: Nat) -> Q.Test:
  Q.Both{Q.Given{Cmp.is_ge(Z.compare32(old,0n))},Q.Given{Nat.is_ne(old,incoming)}}

# These are the ways an incoming alternative would force a change.
# This helper compares alternatives for an already selected root.
def rules(+src: Nat, +target: Nat, +bound: Nat, +part: Nat,
    +exact: Bool, +slot: Bool, +view: Bool, +src2: Nat,
    +target2: Nat, +bound2: Nat, +part2: Nat, +exact2: Bool,
    +slot2: Bool, +view2: Bool) -> O.Conflicts:
  lost_exact : Q.Test = Q.Both{Q.Given{exact},Q.Given{Bool.not(exact2)}}
  lost_slot : Q.Test = Q.Both{Q.Given{slot},Q.Given{Bool.not(slot2)}}
  added_view : Q.Test = Q.Both{Q.Given{Bool.not(view)},Q.Given{view2}}
  flag : O.Conflicts = O.More{O.More{O.One{lost_exact},O.One{lost_slot}},O.One{added_view}}
  identity : O.Conflicts = O.More{O.More{flag,O.One{mismatch(src,src2)}},O.One{mismatch(target,target2)}}
  deeper : Q.Test = Q.Given{Cmp.is_lt(Z.compare32(bound,bound2))}
  O.More{O.More{identity,O.One{deeper}},O.One{mismatch(part,part2)}}

law covers:
  for +src1: Nat
  for +target1: Nat
  for +bound1: Nat
  for +part1: Nat
  for +exact1: Bool
  for +slot1: Bool
  for +view1: Bool
  for +src2: Nat
  for +target2: Nat
  for +bound2: Nat
  for +part2: Nat
  for +exact2: Bool
  for +slot2: Bool
  for +view2: Bool
  {Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2) ==
    Some{Bool.not(Q.matches(O.test(rules(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2))))} : Maybe<&2,Bool>}

# An alternative already present never requires another merge.
law reflexive:
  for +src1: Nat
  for +target1: Nat
  for +bound1: Nat
  for +part1: Nat
  for +exact1: Bool
  for +slot1: Bool
  for +view1: Bool
  {Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src1,target1,bound1,part1,exact1,slot1,view1) == Some{True{}} : Maybe<&2,Bool>}

# A skipped alternative cannot introduce a new obligation later in
# a chain. All three alternatives refer to the same lifetime root.
law transitive:
  for +src1: Nat
  for +target1: Nat
  for +bound1: Nat
  for +part1: Nat
  for +exact1: Bool
  for +slot1: Bool
  for +view1: Bool
  for +src2: Nat
  for +target2: Nat
  for +bound2: Nat
  for +part2: Nat
  for +exact2: Bool
  for +slot2: Bool
  for +view2: Bool
  for +src3: Nat
  for +target3: Nat
  for +bound3: Nat
  for +part3: Nat
  for +exact3: Bool
  for +slot3: Bool
  for +view3: Bool
  for ab: {Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2) == Some{True{}} : Maybe<&2,Bool>}
  for bc: {Model.run(src2,target2,bound2,part2,exact2,slot2,view2,src3,target3,bound3,part3,exact3,slot3,view3) == Some{True{}} : Maybe<&2,Bool>}
  {Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src3,target3,bound3,part3,exact3,slot3,view3) == Some{True{}} : Maybe<&2,Bool>}
