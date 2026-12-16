import Base
import ./NewNode.bend as New
import ./ParseNode.bend as Parse
import ./LifeNewSet.bend as Life
import ./CgLocal.bend as Cg
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Insert.bend as Insert

def new_index(+xs: List<&2,List<&2,Nat>>) ->
  {S.first(New.run(xs,1n,2n)) == S.word(S.rows(xs)) : S.Value}:
  {==}

def life_index(+xs: List<&2,List<&2,Nat>>) ->
  {S.first(Life.run(xs)) == S.word(S.rows(xs)) : S.Value}:
  {==}

def parse_index(+xs: List<&2,List<&2,Nat>>) ->
  {S.first(Parse.run(xs,1n,2n)) == S.word(S.rows(xs)) : S.Value}:
  {==}

def offset(+xs: List<&2,List<&2,Nat>>, +count: Nat, ty: Nat) -> S.Value:
  +i = S.calculate(S.Plus{},False{},S.Exact{},S.word(count),S.word(S.rows(xs)))
  S.seq(i,S.apply(~S.pair,i,S.table(R.extend(xs,[S.bits64(ty)]))))

def local(+xs: List<&2,List<&2,Nat>>, +count: Nat, +ty: Nat) ->
  {Cg.run(xs,count,ty) == offset(xs,count,ty) : S.Value}:
  {==}

def appended_fields(+xs: List<&2,List<&2,Nat>>) ->
  {Insert.run(xs,1n,2n) == R.run(S.table(xs),S.Good{S.Row{[1n,2n,0n]}}) : S.Value}:
  {==}
