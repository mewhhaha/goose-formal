import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# A nonnegative i32 keeps its value when it is widened to a u64.
law value:
  for +a: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a) == S.word(B.extend(31n,32n,a)) : S.Value}
