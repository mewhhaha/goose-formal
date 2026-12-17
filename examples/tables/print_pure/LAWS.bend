import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./SignedAccess.bend as A

def kind(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def child(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

# Integer, float or boolean. A slice or array only qualifies if
# its immediate element is one of these three scalar types.
def scalar(+k: Nat) -> Bool:
  Bool.or(Bool.or(Nat.is_eq(k,3n),Nat.is_eq(k,4n)),Nat.is_eq(k,2n))

def sequence(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(k,6n),Nat.is_eq(k,5n))

def element(+xs: List<&2,List<&2,Nat>>, +j: Nat) -> Bool:
  Bool.and(A.inside(j,S.rows(xs)),scalar(kind(xs,j)))

def accept(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  +k = kind(xs,i)
  Bool.and(A.inside(i,S.rows(xs)),
    Bool.or(scalar(k),Bool.and(sequence(k),element(xs,child(xs,i)))))

# Unwrap at most one reference. Bad indices, chains of references
# and nested containers are not eligible for the pure print path.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  ref = Bool.and(A.inside(i,S.rows(xs)),Nat.is_eq(kind(xs,i),7n))
  Bool.pick(Bool,ref,accept(xs,child(xs,i)),accept(xs,i))

law pure:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,i) == Some{result(xs,i)} : Maybe<&2,Bool>}
