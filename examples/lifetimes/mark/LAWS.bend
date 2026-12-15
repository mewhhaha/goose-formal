import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# Set zero is reserved. A nonpositive or out-of-range set leaves the
# original initialized bytes unchanged. No path appends to the buffer.
def marked(+xs: List<&2,Nat>, +i: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Bool.and(Cmp.is_gt(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.count(xs)))),
    S.replace_byte(xs,i,1n),xs)

law mark:
  for +xs: List<&2,Nat>
  for +i: Nat
  {Model.run(xs,i) == S.buffer(marked(xs,i)) : S.Value}
