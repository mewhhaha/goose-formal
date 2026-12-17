import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A

def named(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n))

def link(+k: Nat) -> Bool:
  Bool.or(Bool.or(Nat.is_eq(k,7n),Nat.is_eq(k,6n)),Nat.is_eq(k,5n))

def pending(k: Nat, size: Nat) -> Bool:
  Bool.and(Nat.is_eq(k,5n),Cmp.is_lt(Z.compare(size,0n)))

def clear(flags: Nat) -> Bool:
  Nat.is_eq(B.masked(64n,flags,256n),0n)

def before(third: Nat) -> Bool:
  Cmp.is_lt(Z.compare32(third,0n))

# The declaration is read only when present. A positive dangling
# declaration faults. The checked bit or a third child rules out a hit.
def decision(present: Bool, inside: Bool, unchecked: Bool, early: Bool, +no: S.Value) -> S.Value:
  S.choose(S.bit(present),
    S.within(inside,S.choose(S.bit(Bool.and(unchecked,early)),S.bit(True{}),no)),no)

def node(+xs: List<&2,List<&2,Nat>>, +d: Nat, no: S.Value) -> S.Value:
  +r = S.row_at(xs,d)
  decision(Cmp.is_ge(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),clear(S.cell(r,1n)),before(S.cell(r,9n)),no)

def child(+xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) -> S.Value:
  +k = S.cell(r,0n)
  +later = S.bit(pending(k,S.cell(r,7n)))
  S.choose(S.bit(named(k)),node(xs,S.cell(r,3n),later),later)

def element(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  S.choose(S.bit(A.inside(j,S.rows(ys))),child(xs,S.row_at(ys,j)),S.bit(False{}))

# For a reference, slice or sized array, inspect exactly one element.
# A negative array size already settles the question.
def inspect(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) -> S.Value:
  +k = S.cell(r,0n)
  next = S.choose(S.bit(link(k)),element(xs,ys,S.cell(r,1n)),S.bit(False{}))
  S.choose(S.bit(named(k)),node(xs,S.cell(r,3n),S.bit(False{})),
    S.choose(S.bit(pending(k,S.cell(r,7n))),S.bit(True{}),next))

def result(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(A.inside(i,S.rows(ys))),inspect(xs,ys,S.row_at(ys,i)),S.bit(False{}))

law unlaid:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == S.predicate(result(xs,ys,i)) : Maybe<&2,Bool>}
