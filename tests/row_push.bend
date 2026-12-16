import Base
import ./NewNode.bend as New
import ./ParseNode.bend as Parse
import ./LifeNewSet.bend as Life
import ./CgLocal.bend as Cg
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Insert.bend as Insert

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
