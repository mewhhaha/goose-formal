import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Endian.bend as E
import ./Write.bend as W

def width() -> W.Width: W.Eight{}
def little() -> Bool: False{}

law append_bytes:
  for +xs: List<&2, Nat>
  for +x: Nat
  {Model.run(xs, x) == W.written(width(), little(), xs, x) : S.Value}

law read_back:
  for +xs: List<&2, Nat>
  for +x: Nat
  {W.readback(width(), little(), S.count(xs), Model.run(xs, x)) ==
   S.Good{E.answer(True{}, W.payload(width(), x))} : S.Value}
