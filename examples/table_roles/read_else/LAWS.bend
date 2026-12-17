import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Model.bend as Model
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Entry

law read_else:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +skip: Bool
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,i,skip),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,i,skip) == S.Good{R.answer(xs,ys,i,Bool.not(skip),i)} : S.Value}
