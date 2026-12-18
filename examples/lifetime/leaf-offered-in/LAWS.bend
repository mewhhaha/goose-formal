import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LeafStamp.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

def matches(xs: List<&2,List<&2,Nat>>,leaf: Nat,a: Nat,e: Nat) -> Bool:
  cell = S.cell(S.row_at(xs,S.bits64(leaf)),0n)
  Nat.is_eq(cell,L.stamp(S.bits64(a),S.bits64(e)))

law offered:
  for +xs: List<&2,List<&2,Nat>>
  for +leaf: Nat
  for +a: Nat
  for +e: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,leaf,a,e),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,leaf,a,e) == Some{matches(xs,leaf,a,e)} : Maybe<&2,Bool>}
