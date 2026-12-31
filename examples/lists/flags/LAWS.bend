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
  for +p2: List<&2, List<&2, Nat>>
  for +p3: Bool
  for +p4: List<&2, Nat>
  for +p5: Nat
  for +p6: S.Atom
  for allowed: {G.eval(Requires.entry(), C.inputs(p0, p1, p2, p3, p4, p5, p6), S.Exact{}) == S.bit(True{}) : S.Value}
  (&answer:Bool -> {Model.run(p0, p1, p2, p3, p4, p5, p6) == Some{answer} : Maybe<&2, Bool>})
