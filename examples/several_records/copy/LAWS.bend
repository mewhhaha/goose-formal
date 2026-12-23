import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def result(i: Nat,rows: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Pair{S.Field{0n,S.Word{i},S.EmptyRecord{}},S.Field{0n,S.Table{rows},S.EmptyRecord{}}}

# The stored array is a table of rows. The array that is read stays one view.
law copy:
  for +last: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,Nat>
  for +i: Nat
  for ok: {S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),S.bit(Nat.is_lt(i,S.count(ys))),S.bit(False{})) == S.bit(True{}) : S.Value}
  {Model.run(last,xs,ys,i) == S.Good{result(i,S.replaced(xs,i,0n,S.cell(ys,i)))} : S.Value}
