import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./PackedMemo.bend as P
import ./Requires.bend as R
import ./Semantics.bend as S

# The frozen branch never reads the row, even when id is out of bounds.
law write:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +p: Nat
  for +v: Nat
  for +frozen: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,id,p,v,frozen),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,p,v,frozen) == S.Good{P.result(xs,S.bits64(id),S.bits64(p),S.bits64(v),frozen)} : S.Value}
