import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def log(last: Nat,full: Bool) -> S.Atom:
  S.Field{0n,S.Word{last},S.Field{1n,S.Bit{full},S.EmptyRecord{}}}

def items(rows: List<&2,List<&2,Nat>>,used: Nat) -> S.Atom:
  S.Field{0n,S.Table{rows},S.Field{1n,S.Word{used},S.EmptyRecord{}}}

# At most one record gets a new scalar. The row changes on every path.
def result(off: Bool,full: Bool,last: Nat,rows: List<&2,List<&2,Nat>>,used: Nat) -> S.Atom:
  match off full:
    case False{} f: S.Pair{log(1n,f),items(rows,used)}
    case True{} True{}: S.Pair{log(last,True{}),items(rows,1n)}
    case True{} False{}: S.Pair{log(last,False{}),items(rows,used)}

law choose:
  for +last: Nat
  for +full: Bool
  for +xs: List<&2,List<&2,Nat>>
  for +used: Nat
  for +i: Nat
  for ok: {S.bit(Nat.is_lt(i,S.rows(xs))) == S.bit(True{}) : S.Value}
  {Model.run(last,full,xs,used,i) ==
    S.Good{result(Nat.is_eq(S.cell(S.row_at(xs,i),0n),0n),full,last,S.replaced(xs,i,1n,2n),used)} : S.Value}
