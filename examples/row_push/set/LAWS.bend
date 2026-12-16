import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def inserted(+rows: List<&2,List<&2,Nat>>) -> S.Atom:
  +none : S.Cell = S.Ones{32n}
  +zero : S.Cell = S.Scalar{0n}
  fields : List<&2,S.Cell> = [none,zero,none,zero,none,none,none,none,none,zero]
  S.Pair{S.Word{S.rows(rows)},S.Table{S.extend_cells(rows,fields)}}

law append_set:
  for +rows: List<&2,List<&2,Nat>>
  {Model.run(rows) == S.Good{inserted(rows)} : S.Value}
