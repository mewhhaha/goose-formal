import Base
import ./Semantics.bend as S
import ./RowPush.bend as R
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.append_argument(xs,row):
  +xs = xs
  +row = row
  +cells = S.argument_fields(L.width(),0n,row)
  %R.materialized(xs,cells) :
    {S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,cells)}}} ==
     S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{_}}} : S.Value}
  {==}

def Safety.total(xs,row):
  +xs = xs
  +row = row
  (L.result(xs,row),L.append_argument(xs,row))
