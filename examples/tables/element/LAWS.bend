import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def kind(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def child(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

def select(active: Bool, inside: Bool, hit: Bool, yes: S.Value, +no: S.Value) -> S.Value:
  Bool.pick(S.Value,active,S.within(inside,Bool.pick(S.Value,hit,yes,no)),no)

def at(+xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, yes: S.Value, no: S.Value) -> S.Value:
  select(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(kind(xs,i),k),yes,no)

def element(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  at(xs,i,5n,S.word(child(xs,i)),S.boundary(True{},0n))

# Resolve at most one reference, then return the array element or -1.
# A negative index skips the read. A nonnegative missing row faults.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  at(xs,i,7n,element(xs,child(xs,i)),element(xs,i))

law lookup:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,i) == result(xs,i) : S.Value}
