import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Links.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./SliceChain.bend as H

# The walk is true exactly when some row on the complete path from the
# first link has the wanted field. The path ends at a negative link and
# never leaves the slice.
law killed:
  for +xs: List<&2,List<&2,Nat>>
  for +first: Nat
  for +field: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,first,field),S.Exact{}) == S.bit(True{}) : S.Value}
  (&ids:List<&2,Nat> -> L.Path(ids,xs,1n,False{},first) &
    {Model.run(xs,first,field) == Some{H.matched(ids,xs,0n,field)} : Maybe<&2,Bool>})
