import Base
import ./MemoField.bend as F
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./PackedMemo.bend as P
import ./Requires.bend as R
import ./Semantics.bend as S

# Return the supplied flag and publish the resulting receiver.
law publish:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +p: Nat
  for +v: Bool
  for +frozen: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,id,p,v,frozen),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,p,v,frozen) == S.Good{P.set(v,xs,S.bits64(id),S.bits64(p),frozen)} : S.Value}

# Split the actual non-frozen post-state into untouched low and high
# slices around the two written bits. A stale key starts from a clean word.
law isolated:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +p: Nat
  for +v: Bool
  for +extra: Nat
  for room: {64n == Nat.add(F.offset(p),2n+extra) : Nat}
  for ok: {G.eval(R.entry(),C.inputs(xs,id,p,v,False{}),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,p,v,False{}) == S.Good{F.framed(xs,S.bits64(id),S.bits64(p),v,extra)} : S.Value}
