import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./StorageGraph.bend as H
import ./Token.bend as V

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+own: Bool,
            ok: {G.eval(Q.entry(),C.inputs(xs,ys,i,own),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {H.allowed(xs,ys,i) == True{} : Bool}:
  +b = H.allowed(xs,ys,i)
  V.enabled(True{},b,V.yes(S.bit(b),ok))
