import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# Test representability using the signed ranks, including the fault case.
law outcome:
  for +a: Nat
  for +b: Nat
  for va: Z.Below(a,Z.weight(32n))
  {Model.run(a,b) == S.checked(S.test(S.Minus{},31n,S.rank(31n,a),S.rank(31n,b)),S.difference(32n,a,b)) : S.Value}

law value:
  for +a: Nat
  for +b: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(a,b) == S.word(S.difference(32n,a,b)) : S.Value}
