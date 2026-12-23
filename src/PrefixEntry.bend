import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./PrefixGraph.bend as H
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Token.bend as V

# The generated entry condition is the premise of the checked proofs.
def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {H.allowed(xs,ys,S.bits64(i)) == True{} : Bool}:
  +b = H.allowed(xs,ys,S.bits64(i))
  V.enabled(True{},b,V.yes(S.bit(b),ok))
