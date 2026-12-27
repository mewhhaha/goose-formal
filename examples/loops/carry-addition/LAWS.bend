import Base
import ./Semantics.bend as S
import ./Model.bend as M

# The carry loop computes addition modulo 2^64, for every input pair.
law wrapped:
  for +a: Nat
  for +b: Nat
  {M.run(a,b) == S.word(S.sum(64n,S.bits64(a),S.bits64(b))) : S.Value}
