import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S

law written:
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +v: Nat
  for ok: {G.eval(E.entry(),C.inputs(ys,i,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(ys,i,v) == S.Good{K.owner(S.replaced(ys,i,1n,v))} : S.Value}
