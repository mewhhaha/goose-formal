import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as M

def matches(xs: List<&2,List<&2,Nat>>, i: Nat, root: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,S.cell(S.row_at(xs,i),0n)),root)

def owns(+xs: List<&2,List<&2,Nat>>, +i: Nat, root: Nat) -> Bool:
  in_range = Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))))
  Bool.and(in_range,matches(xs,i,root))

law ownership:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +root: Nat
  {M.run(xs,i,root) == Some{owns(xs,i,root)} : Maybe<&2,Bool>}
