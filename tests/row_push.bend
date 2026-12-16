import Base
import ./NewNode.bend as New
import ./ParseNode.bend as Parse
import ./LifeNewSet.bend as Life
import ./CgLocal.bend as Cg
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Insert.bend as Insert
import ./Two.bend as Two
import ./Beyond.bend as Beyond

# Inspect the full payload without reducing every i32 sentinel to unary.
# R.materialized connects this form to the ordinary table operation.
def node(+xs: List<&2,List<&2,Nat>>) -> S.Value:
  +none : S.Cell = S.Ones{32n}
  +zero : S.Cell = S.Scalar{0n}
  cells : List<&2,S.Cell> = [zero,zero,S.Scalar{1n},S.Scalar{2n},none,none,none,none,none,none,none,none,none,none]
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,cells)}}}

def new_node(+xs: List<&2,List<&2,Nat>>) ->
  {New.run(xs,1n,2n) == node(xs) : S.Value}:
  {==}

def parse_node(+xs: List<&2,List<&2,Nat>>) ->
  {Parse.run(xs,1n,2n) == node(xs) : S.Value}:
  {==}

def life_set(+xs: List<&2,List<&2,Nat>>) -> S.Value:
  +none : S.Cell = S.Ones{32n}
  +zero : S.Cell = S.Scalar{0n}
  cells : List<&2,S.Cell> = [none,zero,none,zero,none,none,none,none,none,zero]
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(xs,cells)}}}

def life_new_set(+xs: List<&2,List<&2,Nat>>) ->
  {Life.run(xs) == life_set(xs) : S.Value}:
  {==}

def offset(+xs: List<&2,List<&2,Nat>>, +count: Nat, ty: Nat) -> S.Value:
  +i = S.calculate(S.Plus{},False{},S.Exact{},S.word(count),S.word(S.rows(xs)))
  S.seq(i,S.apply(~S.pair,i,S.table(S.extend_cells(xs,[S.Scalar{S.bits64(ty)}]))))

def local(+xs: List<&2,List<&2,Nat>>, +count: Nat, +ty: Nat) ->
  {Cg.run(xs,count,ty) == offset(xs,count,ty) : S.Value}:
  {==}

def appended_fields(+xs: List<&2,List<&2,Nat>>) ->
  {Insert.run(xs,1n,2n) == R.run(S.table(xs),S.Good{S.Row{[1n,2n,0n]}}) : S.Value}:
  +cells : List<&2,S.Cell> = [S.Scalar{1n},S.Scalar{2n},S.Scalar{0n}]
  %R.materialized(xs,cells) :
    {Insert.run(xs,1n,2n) == S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{_}}} : S.Value}
  {==}

# A second append on the RHS must not change the LHS index. The earlier
# row and the second payload survive either value of the guard.
def changed() ->
  {Two.run([[7n,8n,9n]],True{}) ==
    S.Good{S.Pair{S.Word{1n},S.Table{[[7n,8n,9n],[1n,2n,5n],[3n,4n,0n]]}}} : S.Value}:
  {==}

def unchanged() ->
  {Two.run(Nil{},False{}) ==
    S.Good{S.Pair{S.Word{0n},S.Table{[[1n,1n,0n],[3n,4n,0n]]}}} : S.Value}:
  {==}

def missing() ->
  {Beyond.run(Nil{}) == S.Fault{} : S.Value}:
  {==}

# Updating the saved position after another append preserves both the
# entire old prefix and the later row, for arbitrary lengths and payloads.
def earlier(+xs: List<&2,List<&2,Nat>>, +first: List<&2,Nat>, +last: List<&2,Nat>,
            +column: Nat, +value: Nat) ->
  {S.set_row(R.extend(R.extend(xs,first),last),S.rows(xs),column,value) ==
   S.table(R.extend(R.extend(xs,S.set_cell(first,column,value)),last)) : S.Value}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %earlier(t,first,last,column,value) :
        {S.prepend_row(h,S.set_row(R.extend(R.extend(t,first),last),S.rows(t),column,value)) ==
         S.prepend_row(h,_) : S.Value}
      {==}
