import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./EffectSpec.bend as E

# Whether an alternative of the place names the frame and holds a root
# that a cell of the frame refers to.
law recursive:
  for +roots: List<&2,List<&2,Nat>>
  for +sets: List<&2,List<&2,Nat>>
  for +alts: List<&2,List<&2,Nat>>
  for +cells: List<&2,List<&2,Nat>>
  for +frames: List<&2,List<&2,Nat>>
  for +place: Nat
  for +frame: Nat
  {M.run(roots,sets,alts,cells,frames,place,frame) == E.result(S.Exact{},roots,sets,alts,cells,frames,place,frame) : E.Answer()}
