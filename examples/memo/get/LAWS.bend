import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Memo.bend as M
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

law read:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +predicate: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,id,predicate),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,predicate) == S.Good{M.answer(M.bits(xs,id,predicate))} : S.Value}
