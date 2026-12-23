import Base
import ./MarkTail.bend as K
import ./MarkTwice.bend as W
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# The second question is asked only after a no, and it reads the rows
# that the first one returned.
law effect:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  {Model.run(xs,ys,i,j) == K.value(xs,W.result(xs,ys,i,j)) : S.Value}

# Row one has a cached no and row zero has no tail. The second answer is
# stored, and the first one is left as it was.
law second:
  for +x: Nat
  for sign: {Z.high(63n,x) == True{} : Bool}
  for +xs: List<&2,List<&2,Nat>>
  {Model.run(xs,[[x,0n],[0n,1n]],1n,0n) == S.Good{S.Pair{S.Bit{True{}},K.owner(xs,[[x,2n],[0n,1n]])}} : S.Value}
