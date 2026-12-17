import Base
import ./Semantics.bend as S
import ./OperandRows.bend as O
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def answer(xs: List<&2,List<&2,Nat>>, base: Nat, key: Nat) -> S.Atom:
  O.marked(34n,xs,base,key)

law index:
  for +xs: List<&2,List<&2,Nat>>
  for +base: Nat
  for +key: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,base,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,base,key) == S.Good{answer(xs,base,key)} : S.Value}
