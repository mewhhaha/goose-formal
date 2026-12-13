import Base
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Lifetime.bend as O
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.covers(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2):
  Q.negative_decision(O.test(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2)))

def Safety.total(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2):
  +src1 = src1
  +target1 = target1
  +bound1 = bound1
  +part1 = part1
  +exact1 = exact1
  +slot1 = slot1
  +view1 = view1
  +src2 = src2
  +target2 = target2
  +bound2 = bound2
  +part2 = part2
  +exact2 = exact2
  +slot2 = slot2
  +view2 = view2
  (Bool.not(Q.matches(O.test(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2)))),
    L.covers(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2))

def L.reflexive(src1,target1,bound1,part1,exact1,slot1,view1):
  +src1 = src1
  +target1 = target1
  +bound1 = bound1
  +part1 = part1
  +exact1 = exact1
  +slot1 = slot1
  +view1 = view1
  O.to_result(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src1,target1,bound1,part1,exact1,slot1,view1),
    Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src1,target1,bound1,part1,exact1,slot1,view1),
    L.covers(src1,target1,bound1,part1,exact1,slot1,view1,src1,target1,bound1,part1,exact1,slot1,view1),
    ((((((O.keep_self(exact1),O.keep_self(slot1)),
          O.view_self(view1)),
         O.match_self(O.active(src1),src1)),
        O.match_self(O.active(target1),target1)),
       O.depth_self(Z.high(31n,bound1),bound1)),
      O.match_self(O.active(part1),part1)))

def compose(
  +src1: Nat, +target1: Nat, +bound1: Nat, +part1: Nat, +exact1: Bool, +slot1: Bool, +view1: Bool,
  +src2: Nat, +target2: Nat, +bound2: Nat, +part2: Nat, +exact2: Bool, +slot2: Bool, +view2: Bool,
  +src3: Nat, +target3: Nat, +bound3: Nat, +part3: Nat, +exact3: Bool, +slot3: Bool, +view3: Bool,
  ab: O.Checks(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2)),
  bc: O.Checks(L.rules(src2,target2,bound2,part2,exact2,slot2,view2,src3,target3,bound3,part3,exact3,slot3,view3))) ->
  O.Checks(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src3,target3,bound3,part3,exact3,slot3,view3)):
  (a6,apart) = ab
  (a5,abound) = a6
  (a4,atarget) = a5
  (a3,asrc) = a4
  (a2,aview) = a3
  (aexact,aslot) = a2
  (b6,bpart) = bc
  (b5,bbound) = b6
  (b4,btarget) = b5
  (b3,bsrc) = b4
  (b2,bview) = b3
  (bexact,bslot) = b2
  ((((((O.keep(exact1,exact2,exact3,aexact,bexact),O.keep(slot1,slot2,slot3,aslot,bslot)),
        O.view(view1,view2,view3,aview,bview)),
       O.wildcard(src1,src2,src3,asrc,bsrc)),
      O.wildcard(target1,target2,target3,atarget,btarget)),
     O.depth(bound1,bound2,bound3,abound,bbound)),
    O.wildcard(part1,part2,part3,apart,bpart))

def L.transitive(src1,target1,bound1,part1,exact1,slot1,view1,
    src2,target2,bound2,part2,exact2,slot2,view2, src3,target3,bound3,part3,exact3,slot3,view3,ab,bc):
  +src1 = src1
  +target1 = target1
  +bound1 = bound1
  +part1 = part1
  +exact1 = exact1
  +slot1 = slot1
  +view1 = view1
  +src2 = src2
  +target2 = target2
  +bound2 = bound2
  +part2 = part2
  +exact2 = exact2
  +slot2 = slot2
  +view2 = view2
  +src3 = src3
  +target3 = target3
  +bound3 = bound3
  +part3 = part3
  +exact3 = exact3
  +slot3 = slot3
  +view3 = view3
  first = O.of_result(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2),
    Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2),
    L.covers(src1,target1,bound1,part1,exact1,slot1,view1,src2,target2,bound2,part2,exact2,slot2,view2),ab)
  second = O.of_result(L.rules(src2,target2,bound2,part2,exact2,slot2,view2,src3,target3,bound3,part3,exact3,slot3,view3),
    Model.run(src2,target2,bound2,part2,exact2,slot2,view2,src3,target3,bound3,part3,exact3,slot3,view3),
    L.covers(src2,target2,bound2,part2,exact2,slot2,view2,src3,target3,bound3,part3,exact3,slot3,view3),bc)
  checks = compose(src1,target1,bound1,part1,exact1,slot1,view1,
    src2,target2,bound2,part2,exact2,slot2,view2, src3,target3,bound3,part3,exact3,slot3,view3,first,second)
  O.to_result(L.rules(src1,target1,bound1,part1,exact1,slot1,view1,src3,target3,bound3,part3,exact3,slot3,view3),
    Model.run(src1,target1,bound1,part1,exact1,slot1,view1,src3,target3,bound3,part3,exact3,slot3,view3),
    L.covers(src1,target1,bound1,part1,exact1,slot1,view1,src3,target3,bound3,part3,exact3,slot3,view3),checks)
