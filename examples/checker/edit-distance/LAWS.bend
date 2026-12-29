import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as E
import ./Goose.bend as G
import ./BINDINGS.bend as B

law answer:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +limit: Nat
  for allowed: {G.eval(E.entry(),C.inputs(xs,ys,limit),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,limit) == S.word(B.distancespec_answer(xs,ys,limit)) : S.Value}
