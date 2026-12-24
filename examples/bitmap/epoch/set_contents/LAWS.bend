import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./IslandCount.bend as I
import ./Model.bend as Model
import ./Requires.bend as Entry
import ./Semantics.bend as S

# The model reads each argument as its 64-bit pattern.
def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +grown: Nat, +killed: Nat, +island: Nat, root: Nat, value: Nat) -> S.Atom:
  I.outcome(xs,ys,grown,killed,island,S.bits64(root),S.bits64(value))

law set_contents:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +grown: Nat
  for +killed: Nat
  for +island: Nat
  for +root: Nat
  for +value: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,grown,killed,island,root,value),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,grown,killed,island,root,value) == S.Good{final(xs,ys,grown,killed,island,root,value)} : S.Value}
