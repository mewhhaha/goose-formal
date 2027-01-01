import Base
import ./Semantics.bend as S
import ./Model.bend as M

# The carry loop may wrap, and so may each shift and each addition.
law product:
  for +a: Nat
  for +b: Nat
  {M.run(a,b) == S.word(S.multiply(64n,S.bits64(a),S.bits64(b))) : S.Value}
