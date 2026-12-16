import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def width() -> Nat:
  28n

def copied(+row: List<&2,Nat>) -> List<&2,Nat>:
  [S.cell(row,0n), S.cell(row,1n), S.cell(row,2n), S.cell(row,3n),
    S.cell(row,4n), S.cell(row,5n), S.cell(row,6n), S.cell(row,7n),
    S.cell(row,8n), S.cell(row,9n), S.cell(row,10n), S.cell(row,11n),
    S.cell(row,12n), S.cell(row,13n), S.cell(row,14n), S.cell(row,15n),
    S.cell(row,16n), S.cell(row,17n), S.cell(row,18n), S.cell(row,19n),
    S.cell(row,20n), S.cell(row,21n), S.cell(row,22n), S.cell(row,23n),
    S.cell(row,24n), S.cell(row,25n), S.cell(row,26n), S.cell(row,27n)]

def result(+xs: List<&2,List<&2,Nat>>, row: List<&2,Nat>) -> S.Atom:
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_rows(xs,copied(row))}}

law append_argument:
  for +xs: List<&2,List<&2,Nat>>
  for +row: List<&2,Nat>
  {Model.run(xs,row) == S.Good{result(xs,row)} : S.Value}
