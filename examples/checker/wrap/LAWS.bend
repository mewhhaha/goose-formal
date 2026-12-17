import Base
import ./ConstantWrap.bend as W
import ./Model.bend as Model
import ./Semantics.bend as S

# Noninteger type IDs and both 64-bit integer types leave the word
# unchanged. Signed results repeat the highest retained bit.
law wrap:
  for +value: Nat
  for +id: Nat
  {Model.run(value,id) == S.word(W.result(S.bits64(value),S.bits64(id))) : S.Value}
