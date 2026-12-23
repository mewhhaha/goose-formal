import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./SuffixText.bend as T
import ./Model.bend as Model

# At most 18 bytes are left for the number after the letters. Any byte
# there that is not a digit is a failure.
law read_size:
  for +xs: List<&2,Nat>
  for allowed: {G.eval(Requires.entry(),C.inputs(xs),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs) == S.Good{T.size(xs)} : S.Value}
