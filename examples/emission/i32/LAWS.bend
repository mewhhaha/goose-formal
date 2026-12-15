import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Endian.bend as E
import ./Write.bend as W
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

law append_bytes:
  for +xs: List<&2,Nat>
  for +x: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,x),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,x) == W.written(W.Four{},True{},xs,B.low(32n,x)) : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +x: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,x),S.Exact{}) == S.bit(True{}) : S.Value}
  {W.readback(W.Four{},True{},S.count(xs),Model.run(xs,x)) ==
   S.Good{E.answer(True{},B.low(32n,x))} : S.Value}
