import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./ConstantBound.bend as A

# The smallest constant upper bound that the guards before glen give a
# symbol, or -1 when they give none.
law bound:
  for +xs: List<&2,List<&2,Nat>>
  for +limit: Nat
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,limit,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,limit,key) == S.Good{A.answer(A.smallest(xs,limit,S.bits64(key)))} : S.Value}
