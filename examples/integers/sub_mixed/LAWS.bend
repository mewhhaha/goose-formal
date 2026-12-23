import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# The byte is zero extended before the signed 64-bit operation.
law value:
  for +a: Nat
  for +b: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a,b) == S.word(S.difference(64n,S.bits64(a),b)) : S.Value}
