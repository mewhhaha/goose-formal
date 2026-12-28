import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LoanEvent.bend as E
import ./Model.bend as M
import ./Requires.bend as Req
import ./Semantics.bend as S

# A successful write keeps the overflow bit. A full slice keeps both
# the count and the entire slice and sets the overflow bit.
law post:
  for +i: Nat
  for +b: Bool
  for +xs: List<&2,List<&2,Nat>>
  for +tag: Nat
  for +id: Nat
  for ok: {G.eval(Req.entry(),C.inputs(i,b,xs,tag,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(i,b,xs,tag,id) == S.Good{E.after(i,b,xs,tag,id)} : S.Value}
