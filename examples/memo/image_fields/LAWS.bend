import Base
import ./ImageRule.bend as A
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Model.bend as M
import ./Goose.bend as G
import ./Semantics.bend as S

# Includes calls outside the graph contract and their faults.
law image:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == A.result(xs,ys,i) : Maybe<&2,Bool>}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> {M.run(xs,ys,i) == Some{b} : Maybe<&2,Bool>})
