import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

def kind(row: List<&2,Nat>) -> Nat:
  B.extend(31n,32n,S.cell(row,2n))

def last(row: List<&2,Nat>) -> Nat:
  S.cell(row,5n)

# F_DIVERGES, return, break or continue.
def stop(+row: List<&2,Nat>) -> Q.Test:
  +tag = kind(row)
  Q.Either{Q.Either{Q.Either{Q.HighBit{S.cell(row,1n),36n},Q.EqualTo{tag,33n}},
    Q.EqualTo{tag,34n}},Q.EqualTo{tag,35n}}

def child(+xs: List<&2,List<&2,Nat>>, +at: Nat) -> S.Value:
  S.within(Nat.is_lt(at,S.rows(xs)),S.bit(Q.matches(stop(S.row_at(xs,at)))))

def branch(hit: Bool, block: Bool, valid: Bool, tail: S.Value) -> S.Value:
  Bool.pick(S.Value,hit,S.bit(True{}),Bool.pick(S.Value,Bool.and(block,valid),tail,S.bit(False{})))

def visit(xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  +j = last(row)
  branch(Q.matches(stop(row)),Nat.is_eq(kind(row),11n),Cmp.is_ge(Z.compare32(j,0n)),child(xs,B.extend(31n,32n,j)))

# Inspect only the final child of a nonempty block.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.bit(False{}),
    S.within(Nat.is_lt(i,S.rows(xs)),visit(xs,S.row_at(xs,i))))

law cold:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,i) == S.predicate(result(xs,i)) : Maybe<&2,Bool>}
