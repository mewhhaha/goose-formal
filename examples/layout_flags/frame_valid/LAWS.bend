import Base
import ./FlagField.bend as F
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

law valid:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id) == Some{F.valid(xs,id,21n)} : Maybe<&2,Bool>}
