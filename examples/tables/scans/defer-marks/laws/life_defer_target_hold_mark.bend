import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as Req
import ./LastMark.bend as D

def column() -> Nat:
  2n

# Search newest to oldest. A miss returns the signed sentinel -1.
law latest:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,key) == S.Good{D.last(S.rows(xs),xs,S.bits64(key),column())} : S.Value}
