import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./Model.bend as Model
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Entry

law read_if:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +active: Bool
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,i,active),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,i,active) == S.Good{R.answer(xs,ys,i,active,0n)} : S.Value}
