import Base
import ./Capture.bend as C
import ./CursorMatch.bend as M
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# With v the cursor and n the length of the literal, the answer is true
# exactly when v+n does not pass the end and the n bytes at v are those
# of the literal. Only then does the cursor move, by n.
law expect:
  for +text: List<&2,Nat>
  for +pos: Nat
  for +literal: List<&2,Nat>
  for allowed: {G.eval(Requires.entry(),C.inputs(text,pos,literal),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(text,pos,literal) == S.Good{M.result(text,S.bits64(pos),literal)} : S.Value}
