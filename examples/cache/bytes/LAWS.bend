import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./SpongeText.bend as T
import ./Model.bend as Model

# The length is absorbed first, then the bytes as little-endian words.
law absorb_bytes:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +words: Nat
  for +xs: List<&2,Nat>
  for allowed: {G.eval(Requires.entry(),C.inputs(a,b,c,d,words,xs),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a,b,c,d,words,xs) == S.Good{T.record(T.bytes(xs,T.Lanes{a,b,c,d,words}))} : S.Value}
