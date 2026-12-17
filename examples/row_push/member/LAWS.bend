import Base
import ./Semantics.bend as S
import ./OperandRows.bend as O
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def answer(xs: List<&2,List<&2,Nat>>, base: Nat, field: Nat) -> S.Atom:
  O.member(xs,base,field)

law member:
  for +xs: List<&2,List<&2,Nat>>
  for +base: Nat
  for +field: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,base,field),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,base,field) == S.Good{answer(xs,base,field)} : S.Value}
