import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Product.bend as P
import ./Requires.bend as Requires
import ./Semantics.bend as S

# Includes overflow. Negative products may have magnitude 2^31.
law outcome:
  for +a: Nat
  for +b: Nat
  {Model.run(a,b) == S.checked(P.exact_at(31n,a,b),S.multiply(32n,a,b)) : S.Value}

# An exact signed product must fit before we can use the low 32 bits.
law value:
  for +a: Nat
  for +b: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a,b) == S.word(S.multiply(32n,a,b)) : S.Value}
