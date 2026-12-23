import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RootNumber.bend as N
import ./RootStore.bend as R

def Allowed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) == S.bit(True{}) : S.Value}

# R.after states the result. A root and kind that the key's list already
# holds change nothing. Otherwise one row is appended to `roots`: it links
# to the old head of the list, or to -1, and becomes the new head. Every
# older row keeps its place and its link, so other lists stay the same.
law added:
  for +rows: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +value: Nat
  for +root: Nat
  for +kind: Nat
  for allowed: Allowed(rows,xs,ys,value,root,kind)
  {M.run(rows,xs,ys,value,root,kind) ==
   R.after(Z.high(63n,B.low(64n,value)),rows,xs,ys,B.low(64n,value),N.index(63n,value),
     B.low(32n,B.low(64n,value)),B.low(32n,B.low(64n,root)),B.low(32n,B.low(64n,kind))) : S.Value}
