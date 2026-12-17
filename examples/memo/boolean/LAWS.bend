import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MemoInsert.bend as I
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

# A cached Boolean uses 2 for true and 1 for false. Zero is reserved for a miss.
law write:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +k: Nat
  for +b: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,id,k,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,k,b) == S.Good{I.result(xs,id,k,Bool.pick(Nat,b,2n,1n))} : S.Value}
