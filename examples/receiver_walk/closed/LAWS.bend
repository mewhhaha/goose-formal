import Base
import ./MarkTail.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# The result holds the caller's answer and every answer stored by the
# calls below it.
law effect:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == K.value(xs,K.result(xs,ys,i)) : S.Value}

# Row one leads to row zero, which has no tail. The caller stores its
# answer in the table that the inner call returned, so both rows are set.
law nested:
  for +x: Nat
  for sign: {Z.high(63n,x) == True{} : Bool}
  for +k: Nat
  for +a: Nat
  for +b: Nat
  {Model.run([[a,b],[k,0n]],[[x,0n],[1n,0n]],1n) ==
   S.Good{S.Pair{S.Bit{True{}},K.owner([[a,b],[k,0n]],[[x,2n],[1n,2n]])}} : S.Value}
