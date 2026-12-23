import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S

# The answer uses the width from before the write.
law marked:
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {G.eval(E.entry(),C.inputs(ys,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(ys,i) == S.Good{K.answer(ys,i)} : S.Value}
