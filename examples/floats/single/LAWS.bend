import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Req
import ./Semantics.bend as S

# The opcode of f32.const, then the four bytes of the value rounded to
# f32, lowest first.
law emit:
  for +xs: List<&2,Nat>
  for +value: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,value),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,value) == S.Good{S.Buffer{xs,67n <> S.byte_image(4n,S.demoted64(value))}} : S.Value}
