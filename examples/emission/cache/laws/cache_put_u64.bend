import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Endian.bend as E
import ./Write.bend as W

def wide() -> Bool: True{}
def width() -> W.Width: W.Eight{}
def little() -> Bool: True{}

law append_bytes:
  for +xs: List<&2, Nat>
  for +x: Nat
  {Model.run(xs, x) == W.written(width(), little(), xs, x) : S.Value}

law read_back:
  for +xs: List<&2, Nat>
  for +x: Nat
  {W.readback(width(), little(), S.count(xs), Model.run(xs, x)) ==
   S.Good{E.answer(True{}, W.payload(width(), x))} : S.Value}

law recover_input:
  for +xs: List<&2,Nat>
  for +x: Nat
  for fits: Z.Below(x,Z.weight(W.bits(width())))
  {W.readback(width(),True{},S.count(xs),Model.run(xs,x)) ==
   S.Good{E.answer(True{},x)} : S.Value}
