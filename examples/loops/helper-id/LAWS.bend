import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Requires

law defined:
  for +p0: List<&2, Nat>
  for +p1: Nat
  for +p2: Nat
  for +p3: Nat
  for allowed: {G.eval(Requires.entry(), C.inputs(p0, p1, p2, p3), S.Exact{}) == S.bit(True{}) : S.Value}
  (&answer:S.Atom -> {Model.run(p0, p1, p2, p3) == S.Good{answer} : S.Value})
