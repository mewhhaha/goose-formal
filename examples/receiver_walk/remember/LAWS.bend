import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S

# The stored width encodes the returned answer.
law kept:
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +b: Bool
  for ok: {G.eval(E.entry(),C.inputs(ys,i,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(ys,i,b) == S.Good{K.kept(ys,i,b)} : S.Value}
