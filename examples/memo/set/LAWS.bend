import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MemoInsert.bend as I
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

# Even a truncated slot or an over-wide value has an exact result.
# TwoBits.frame proves preservation of the other bits for a two-bit value.
law write:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +k: Nat
  for +v: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,id,k,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,k,v) == S.Good{I.result(xs,id,k,v)} : S.Value}
