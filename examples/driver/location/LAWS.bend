import Base
import ./Semantics.bend as S
import ./Capture.bend as C
import ./LocationText.bend as T
import ./Model.bend as Model
import ./Goose.bend as G
import ./Requires.bend as Requires

# The function appends "<unknown>" for a token that isn't in the table
# and "<source>" for a file that isn't. Otherwise it appends the file's
# path, the line and the column. T.described says which bytes these are.
law described:
  for +p0: List<&2, Nat>
  for +p1: List<&2, List<&2, Nat>>
  for +p2: List<&2, List<&2, Nat>>
  for +p3: Nat
  for +p4: List<&2, Nat>
  for allowed: {G.eval(Requires.entry(), C.inputs(p0, p1, p2, p3, p4), S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(p0, p1, p2, p3, p4) == S.Good{S.Buffer{p4,T.described(p0,p1,p2,S.bits64(p3))}} : S.Value}
