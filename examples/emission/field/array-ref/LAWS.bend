import Base
import ./ArrayRef.bend as A
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./SearchCounter.bend as Q
import ./Semantics.bend as S

# The cached image query comes first and can change its cache. An image
# gets a new reference that is declared empty and then set to the base of
# the value. Any other value gets the number of its channel, or a new
# reference to it. Only the writers touch the second record.
law refer:
  for +nodes: List<&2,List<&2,Nat>>
  for +types: List<&2,List<&2,Nat>>
  for +out: List<&2,Nat>
  for +serial: Nat
  for +channels: List<&2,List<&2,Nat>>
  for +value: Nat
  for +id: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(nodes,types,out,serial,channels,value,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(nodes,types,out,serial,channels,value,id) ==
   A.selected(X.run(S.Exact{},nodes,types,B.low(64n,id)),nodes,S.Good{A.stored(out,B.low(64n,serial),channels,B.low(64n,value))},
     S.Good{Q.outcome(Q.found(channels,B.low(64n,value)),out,B.low(64n,serial),channels,B.low(64n,value))}) : S.Value}
