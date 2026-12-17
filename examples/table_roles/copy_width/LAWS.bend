import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Model.bend as Model
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Entry

law copy_width:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,i) == S.Good{R.copied(xs,ys,i)} : S.Value}
