import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOffset.bend as O

# For -1-t-x the valid inputs are precisely those where x+t fits.
# The result is the bitwise complement of that sum.
law outcome:
  for +x: Nat
  for valid: Z.Below(x,Z.weight(32n))
  {Model.run(x) == S.checked(S.safe(S.Plus{},31n,x,999n),O.answer(32n,999n,x)) : S.Value}

law value:
  for +x: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(x),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(x) == S.word(O.answer(32n,999n,x)) : S.Value}
