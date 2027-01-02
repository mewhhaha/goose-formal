import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# A u32 fits in i32 exactly when its high bit is clear.
law outcome:
  for +a: Nat
  {Model.run(a) == S.checked(Bool.not(Z.high(31n,a)),a) : S.Value}

law value:
  for +a: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a) == S.word(a) : S.Value}
