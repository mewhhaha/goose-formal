import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def ty(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),10n)

def kind(ys: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),0n)

def key(ys: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),14n)

def select(has: Bool, inside: Bool, integer: Bool, index: Bool, j: Nat, +fallback: Nat) -> S.Value:
  Bool.pick(S.Value,has,
    S.within(inside,S.word(Bool.pick(Nat,Bool.and(integer,index),j,fallback))),S.word(fallback))

def found(+ys: List<&2,List<&2,Nat>>, +t: Nat, fallback: Nat) -> S.Value:
  +j = B.extend(31n,32n,t)
  select(Cmp.is_ge(Z.compare32(t,0n)),Nat.is_lt(j,S.rows(ys)),Nat.is_eq(kind(ys,j),3n),
    Cmp.is_ge(Z.compare(key(ys,j),0n)),j,fallback)

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +fallback: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(fallback),
    S.within(Nat.is_lt(i,S.rows(xs)),found(ys,ty(xs,i),fallback)))

# Accept an integer type only if it has an associated index type.
law lookup:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +fallback: Nat
  {Model.run(xs,ys,i,fallback) == result(xs,ys,i,fallback) : S.Value}
