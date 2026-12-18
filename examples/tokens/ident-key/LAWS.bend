import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./KeyValue.bend as V

# Negative identifiers are canonical text_start IDs. A non-interned
# token needs its [start,end) range and returns the low 31 hash bits.
# Out-of-range IDs return the low bits of the seed.
law key:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Req.entry(),C.inputs(data,rows,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(data,rows,id) == S.Good{V.result(data,rows,id)} : S.Value}
