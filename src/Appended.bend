import Base
import ./Semantics.bend as S

# The compiled code compares its cursor with the end of the byte that it
# has just appended. Both are the old length and one more.
def end(+xs: List<&2,Nat>, +w: Nat) -> {Nat.cmp(Nat.add(S.count(xs),1n),S.count(S.append(xs,w))) == EQ{} : Cmp}:
  match xs:
    case Nil{}: {==}
    case x <> rest: end(rest,w)
