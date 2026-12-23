import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S

law erase:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +x: Nat
  for +y: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,i,x,y),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,i,x,y) == S.Good{P.owner(P.edited(P.Clear{},xs,i,x),P.summary(P.edited(P.Clear{},xs,i,x),ys,i,P.group(i),y),S.EmptyRecord{})} : S.Value}
