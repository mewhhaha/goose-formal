import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Requires

law defined:
  for +p0: List<&2, List<&2, Nat>>
  for +p1: Bool
  for +p2: List<&2, Nat>
  for +p3: Nat
  for +p4: Nat
  for +p5: Bool
  for +p6: Nat
  for +p7: Bool
  for allowed: {G.eval(Requires.entry(), C.inputs(p0, p1, p2, p3, p4, p5, p6, p7), S.Exact{}) == S.bit(True{}) : S.Value}
  (&answer:S.Atom -> {Model.run(p0, p1, p2, p3, p4, p5, p6, p7) == S.Good{answer} : S.Value})
