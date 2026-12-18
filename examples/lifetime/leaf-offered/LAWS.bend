import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LeafStamp.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

def activation(fs: List<&2,List<&2,Nat>>,frame: Nat) -> Nat:
  S.cell(S.row_at(fs,frame),31n)

def matches(fs: List<&2,List<&2,Nat>>,epoch: Nat,xs: List<&2,List<&2,Nat>>,frame: Nat,leaf: Nat) -> Bool:
  cell = S.cell(S.row_at(xs,S.bits64(leaf)),0n)
  Nat.is_eq(cell,L.stamp(activation(fs,frame),epoch))

law current:
  for +fs: List<&2,List<&2,Nat>>
  for +epoch: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +leaf: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(fs,epoch,xs,frame,leaf),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(fs,epoch,xs,frame,leaf) == Some{matches(fs,epoch,xs,frame,leaf)} : Maybe<&2,Bool>}
