import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Requires

law defined:
  for +p0: List<&2, List<&2, Nat>>
  for +p1: List<&2, List<&2, Nat>>
  for +p2: Nat
  for allowed: {G.eval(Requires.entry(), C.inputs(p0, p1, p2), S.Exact{}) == S.bit(True{}) : S.Value}
  (&answer:Bool -> {Model.run(p0, p1, p2) == Some{answer} : Maybe<&2, Bool>})
