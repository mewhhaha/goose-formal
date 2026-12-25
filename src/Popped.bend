import Base
import ./Semantics.bend as S

# A table that has just got a row, and loses it again. A run that removes a
# row looks at the first row and the rows behind it, so it takes the table
# apart. What is left of it is the table from before.
def head(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) -> List<&2,Nat>:
  match xs:
    case Nil{}: S.materialize(cells)
    case x <> rest: x

def rest(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: Nil{}
    case x <> more: S.extend_cells(more,cells)

def apart(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) ->
  {S.extend_cells(xs,cells) == head(xs,cells) <> rest(xs,cells) : List<&2,List<&2,Nat>>}:
  match xs:
    case Nil{}: {==}
    case x <> more: {==}

def before(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) ->
  {S.front(rest(xs,cells),head(xs,cells)) == xs : List<&2,List<&2,Nat>>}:
  match xs:
    case Nil{}: {==}
    case x <> more:
      %Equal.sym(List<&2,List<&2,Nat>>,S.extend_cells(more,cells),head(more,cells) <> rest(more,cells),apart(more,cells)) :
        {S.front(_,x) == x <> more : List<&2,List<&2,Nat>>}
      %Equal.sym(List<&2,List<&2,Nat>>,S.front(rest(more,cells),head(more,cells)),more,before(more,cells)) :
        {x <> _ == x <> more : List<&2,List<&2,Nat>>}
      {==}

def dropped(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) ->
  {S.drop_row(S.Good{S.Table{S.extend_cells(xs,cells)}}) == S.Good{S.Table{xs}} : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,S.extend_cells(xs,cells),head(xs,cells) <> rest(xs,cells),apart(xs,cells)) :
    {S.drop_row(S.Good{S.Table{_}}) == S.Good{S.Table{xs}} : S.Value}
  %Equal.sym(List<&2,List<&2,Nat>>,S.front(rest(xs,cells),head(xs,cells)),xs,before(xs,cells)) :
    {S.Good{S.Table{_}} == S.Good{S.Table{xs}} : S.Value}
  {==}

# A run for any first row and any rows behind it, on such a table.
def closed(-run: @+ys:List<&2,List<&2,Nat>> -> S.Value, -end: @+zs:List<&2,List<&2,Nat>> -> S.Value,
           +xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>,
           ran: {run(head(xs,cells) <> rest(xs,cells)) == end(S.front(rest(xs,cells),head(xs,cells))) : S.Value}) ->
  {run(S.extend_cells(xs,cells)) == end(xs) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,S.extend_cells(xs,cells),head(xs,cells) <> rest(xs,cells),apart(xs,cells)) :
    {run(_) == end(xs) : S.Value}
  %before(xs,cells) : {run(head(xs,cells) <> rest(xs,cells)) == end(_) : S.Value}
  ran
