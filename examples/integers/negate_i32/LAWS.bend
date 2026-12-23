import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# The lowest i32 has no negation.
law value:
  for +a: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a) == S.word(S.difference(32n,0n,a)) : S.Value}
