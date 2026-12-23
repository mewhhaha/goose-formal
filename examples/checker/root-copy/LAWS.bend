import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RootNumber.bend as N
import ./RootShare.bend as Share

def Allowed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +destination: Nat, +source: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,destination,source),S.Exact{}) == S.bit(True{}) : S.Value}

# Share.copied states the outcome for the two heads. A source without a
# list, or with the same head, changes nothing. A destination without a
# list takes over the source's head and no row is added. Otherwise the
# rows of the source's list are added for the destination one by one, up
# to the destination's old head, each as check_add_root adds it.
law copied:
  for +rows: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +destination: Nat
  for +source: Nat
  for allowed: Allowed(rows,xs,ys,destination,source)
  {M.run(rows,xs,ys,destination,source) ==
   Share.copied(rows,xs,ys,B.low(64n,destination),N.index(63n,destination),B.low(64n,source),N.index(63n,source)) : S.Value}
