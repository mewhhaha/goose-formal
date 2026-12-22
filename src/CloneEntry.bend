import Base
import ./Capture.bend as C
import ./CloneGraph.bend as H
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Token.bend as V

def Allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,id: Nat,depth: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id,depth),S.Exact{}) == S.bit(True{}) : S.Value}

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+depth: Nat,
            ok: Allowed(xs,ys,id,depth)) -> {H.allowed(xs,ys,S.bits64(id),S.bits64(depth)) == True{} : Bool}:
  +b = H.allowed(xs,ys,S.bits64(id),S.bits64(depth))
  V.enabled(True{},b,V.yes(S.bit(b),ok))
