import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# A checked cast to i32 keeps the low 32 bits of a value below 2^31.
law value:
  for +a: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a) == S.word(B.low(32n,a)) : S.Value}
