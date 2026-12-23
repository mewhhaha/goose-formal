import Base
import ./MarkChain.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S

# The result holds the table after every write made on the way,
# whether the walk stops at a marked row or runs out of links.
law effect:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == K.result(xs,ys,i) : S.Value}

# A self-link reads the mark left by the visit before it. A walk that
# kept the entry's table would never see it and would run out of fuel.
law revisit:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +k: Nat
  for +w: Nat
  {Model.run([0n,0n] <> xs,[k,w] <> ys,0n) == S.Good{K.answer(False{},[0n,0n] <> xs,[k,1n] <> ys)} : S.Value}
