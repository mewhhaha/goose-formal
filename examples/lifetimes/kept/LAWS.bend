import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def byte(xs: List<&2,Nat>, i: Nat) -> Nat:
  match xs i:
    case Nil{} _: 0n
    case x <> rest 0n: x
    case x <> rest 1n+j: byte(rest,j)

# Set zero stands for no set and is always kept. Any other set has to be
# inside the array and marked with a nonzero byte.
def kept(+xs: List<&2,Nat>, +i: Nat) -> Bool:
  Bool.or(Cmp.is_le(Z.compare(i,0n)),
    Bool.and(Cmp.is_lt(Z.compare(i,S.count(xs))),Nat.is_ne(byte(xs,i),0n)))

law lookup:
  for +xs: List<&2,Nat>
  for +i: Nat
  {Model.run(xs,i) == Some{kept(xs,i)} : Maybe<&2,Bool>}
